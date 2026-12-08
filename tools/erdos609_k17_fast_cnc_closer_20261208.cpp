#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace fs = std::filesystem;

struct CnfData {
    int nvars = 0;
    int m0 = 0;
    std::vector<std::vector<int>> clauses;
    std::vector<int> cands_v0;
    std::vector<int> cands_g0;
};

static void load_dimacs(const std::string& path, CnfData& out) {
    std::ifstream in(path);
    if (!in.is_open()) {
        std::cerr << "Cannot open CNF: " << path << "\n";
        std::exit(2);
    }
    out.nvars = 0;
    out.clauses.clear();
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == 'c') continue;
        if (line[0] == 'p') {
            std::stringstream ss(line);
            std::string p, cnf;
            int nc = 0;
            ss >> p >> cnf >> out.nvars >> nc;
            out.clauses.reserve(nc);
            continue;
        }
        std::stringstream ss(line);
        std::vector<int> cl;
        int x;
        while (ss >> x && x != 0) cl.push_back(x);
        out.clauses.push_back(std::move(cl));
    }
    out.m0 = (int)out.clauses.size();
    for (int e = 5; e < 16; ++e) {
        for (int c = 1; c <= 3; ++c) out.cands_v0.push_back(e * 4 + c + 1);
    }
    for (int e = 10; e < 16; ++e) out.cands_g0.push_back(272 * 4 + e * 4 + 1);
    for (int e = 0; e < 136; ++e) out.cands_g0.push_back(e * 4 + 1);
    // Also add interior Color 1,2,3 edges on vertices 1..10 as deep fallback branching pool
    for (int e = 16; e < 136; ++e) {
        for (int c = 1; c <= 3; ++c) out.cands_v0.push_back(e * 4 + c + 1);
    }
}

struct FastBcp {
    int nvars = 0;
    int m0 = 0;
    std::vector<int> pool;
    std::vector<int> c_off;
    std::vector<int> c_len;
    std::vector<std::vector<int>> watches;
    std::vector<std::pair<int, int>> units;
    std::vector<int8_t> val;
    std::vector<int> reason;
    std::vector<int> trail;

    int widx(int lit) const { return lit + nvars; }

    void init(const CnfData& cnf) {
        nvars = cnf.nvars;
        m0 = cnf.m0;
        c_off.assign(m0 + 1, 0);
        c_len.assign(m0 + 1, 0);
        watches.assign(2 * nvars + 1, {});
        val.assign(nvars + 1, 0);
        reason.assign(nvars + 1, 0);
        trail.reserve(nvars + 1);
        size_t tot = 0;
        for (const auto& c : cnf.clauses) tot += c.size();
        pool.reserve(tot + 16);
        for (int i = 0; i < m0; ++i) {
            int cid = i + 1;
            std::vector<int> t;
            for (int lit : cnf.clauses[i]) {
                bool dup = false;
                for (int x : t) if (x == lit) { dup = true; break; }
                if (!dup) t.push_back(lit);
            }
            c_off[cid] = (int)pool.size();
            c_len[cid] = (int)t.size();
            for (int x : t) pool.push_back(x);
            if (t.size() == 1) {
                units.push_back({cid, t[0]});
            } else if (t.size() >= 2) {
                watches[widx(t[0])].push_back(cid);
                watches[widx(t[1])].push_back(cid);
            }
        }
    }

    inline void reset() {
        for (int v : trail) {
            val[v] = 0;
            reason[v] = 0;
        }
        trail.clear();
    }

    inline bool enqueue(int lit, int rcid) {
        int v = lit > 0 ? lit : -lit;
        int8_t want = lit > 0 ? 1 : -1;
        int8_t cur = val[v];
        if (cur == 0) {
            val[v] = want;
            reason[v] = rcid;
            trail.push_back(v);
            return true;
        }
        return cur == want;
    }

    int propagate(const std::vector<int>& cube, int* out_prop_cnt = nullptr) {
        reset();
        for (size_t j = 0; j < cube.size(); ++j) {
            if (!enqueue(cube[j], m0 + (int)j + 1)) return m0 + (int)j + 1;
        }
        for (const auto& u : units) {
            if (!enqueue(u.second, u.first)) return u.first;
        }
        size_t head = 0;
        while (head < trail.size()) {
            int v = trail[head++];
            int false_lit = (val[v] == 1) ? -v : v;
            auto& wl = watches[widx(false_lit)];
            size_t i = 0;
            while (i < wl.size()) {
                int cid = wl[i];
                int off = c_off[cid];
                int len = c_len[cid];
                if (pool[off] == false_lit) std::swap(pool[off], pool[off + 1]);
                int first = pool[off];
                int8_t fv = val[first > 0 ? first : -first];
                int8_t fw = first > 0 ? 1 : -1;
                if (fv == fw) { ++i; continue; }
                bool moved = false;
                for (int k = 2; k < len; ++k) {
                    int lk = pool[off + k];
                    if (val[lk > 0 ? lk : -lk] != (lk > 0 ? -1 : 1)) {
                        std::swap(pool[off + 1], pool[off + k]);
                        watches[widx(pool[off + 1])].push_back(cid);
                        wl[i] = wl.back();
                        wl.pop_back();
                        moved = true;
                        break;
                    }
                }
                if (moved) continue;
                if (fv == 0) {
                    enqueue(first, cid);
                    ++i;
                } else {
                    return cid;
                }
            }
        }
        if (out_prop_cnt) *out_prop_cnt = (int)trail.size();
        return 0;
    }

    std::string emit_bcp_lrat(const std::vector<int>& cube, int conflict_cid) {
        auto get_lits = [&](int cid_q, std::vector<int>& out) {
            out.clear();
            if (cid_q <= m0) {
                int off = c_off[cid_q], len = c_len[cid_q];
                for (int k = 0; k < len; ++k) out.push_back(pool[off + k]);
            } else {
                out.push_back(cube[cid_q - m0 - 1]);
            }
        };
        std::vector<uint8_t> need_v(nvars + 1, 0);
        std::unordered_set<int> used_cids;
        std::vector<int> tmp;
        get_lits(conflict_cid, tmp);
        for (int x : tmp) need_v[x > 0 ? x : -x] = 1;
        used_cids.insert(conflict_cid);
        std::vector<int> hints_rev;
        hints_rev.push_back(conflict_cid);
        for (int idx = (int)trail.size() - 1; idx >= 0; --idx) {
            int v = trail[idx];
            if (need_v[v] && reason[v] != 0) {
                int rcid = reason[v];
                if (used_cids.insert(rcid).second) {
                    hints_rev.push_back(rcid);
                    get_lits(rcid, tmp);
                    for (int x : tmp) need_v[x > 0 ? x : -x] = 1;
                }
            }
        }
        std::reverse(hints_rev.begin(), hints_rev.end());
        std::ostringstream oss;
        oss << (m0 + (int)cube.size() + 1) << " 0 ";
        for (int h : hints_rev) oss << h << " ";
        oss << "0\n";
        return oss.str();
    }
};

static bool verify_pure_rup_in_memory(
    const CnfData& cnf,
    const std::vector<int>& cube,
    const std::string& lrat_text,
    int& out_rup_steps,
    int& out_del_steps
) {
    int m0 = cnf.m0;
    int m_tot = m0 + (int)cube.size();
    std::unordered_map<int, std::vector<int>> learned;
    std::vector<int8_t> val(cnf.nvars + 1, 0);
    std::vector<int> trail;
    auto reset_v = [&]() {
        for (int v : trail) val[v] = 0;
        trail.clear();
    };
    auto assign_lit = [&](int lit) -> bool {
        int v = lit > 0 ? lit : -lit;
        int8_t w = lit > 0 ? 1 : -1;
        if (val[v] == 0) { val[v] = w; trail.push_back(v); return true; }
        return val[v] == w;
    };
    auto get_cl = [&](int cid) -> const std::vector<int>* {
        if (cid >= 1 && cid <= m0) return &cnf.clauses[cid - 1];
        auto it = learned.find(cid);
        if (it != learned.end()) return &it->second;
        return nullptr;
    };
    std::vector<int> unit_tmp(1, 0);

    out_rup_steps = 0;
    out_del_steps = 0;
    bool derived_empty = false;
    std::istringstream iss(lrat_text);
    std::string line;
    while (std::getline(iss, line)) {
        if (line.empty()) continue;
        std::stringstream ss(line);
        int first_id = 0;
        if (!(ss >> first_id)) continue;
        std::string second_tok;
        if (!(ss >> second_tok)) continue;
        if (second_tok == "d") {
            int dcid;
            while (ss >> dcid && dcid != 0) {
                learned.erase(dcid);
                out_del_steps++;
            }
            continue;
        }
        std::vector<int> lits;
        int x = std::atoi(second_tok.c_str());
        if (x != 0) {
            lits.push_back(x);
            while (ss >> x && x != 0) lits.push_back(x);
        }
        std::vector<int> hints;
        while (ss >> x && x != 0) {
            if (x < 0) return false; // RAT forbidden!
            hints.push_back(x);
        }
        reset_v();
        bool conflict = false;
        for (int lit : lits) {
            if (!assign_lit(-lit)) { conflict = true; break; }
        }
        for (size_t hi = 0; hi < hints.size() && !conflict; ++hi) {
            int h = hints[hi];
            const std::vector<int>* pcl = nullptr;
            if (h > m0 && h <= m_tot) {
                unit_tmp[0] = cube[h - m0 - 1];
                pcl = &unit_tmp;
            } else {
                pcl = get_cl(h);
            }
            if (!pcl) return false;
            int unk_cnt = 0;
            int unk_lit = 0;
            bool sat = false;
            for (int clit : *pcl) {
                int v = clit > 0 ? clit : -clit;
                int8_t w = clit > 0 ? 1 : -1;
                if (val[v] == w) { sat = true; break; }
                if (val[v] == 0) {
                    unk_cnt++;
                    unk_lit = clit;
                    if (unk_cnt > 1) break;
                }
            }
            if (sat || unk_cnt > 1) return false;
            if (unk_cnt == 0) { conflict = true; break; }
            assign_lit(unk_lit);
        }
        if (!conflict) return false;
        out_rup_steps++;
        if (lits.empty()) {
            derived_empty = true;
            break;
        }
        learned[first_id] = std::move(lits);
    }
    return derived_empty;
}

static std::vector<int> parse_csv(const std::string& s) {
    std::vector<int> r;
    std::stringstream ss(s);
    std::string t;
    while (std::getline(ss, t, ',')) if (!t.empty()) r.push_back(std::atoi(t.c_str()));
    return r;
}

static std::string join_ints(const std::vector<int>& v, const char* sep) {
    std::ostringstream oss;
    for (size_t i = 0; i < v.size(); ++i) { if (i) oss << sep; oss << v[i]; }
    return oss.str();
}

struct LeafRecord {
    std::vector<int> cube;
    std::string kind;
    std::string lrat_path;
    int rup_steps = 0;
    int del_steps = 0;
    size_t lrat_bytes = 0;
};

struct WorkerCtx {
    const CnfData* cnf = nullptr;
    FastBcp bcp;
    int tid = 0;
    std::string tag;
    std::string out_lrat_dir;
    std::string shm_dir;
    int pre_v0_depth = 3;
    int fast_timeout_s = 3;
    int mid_timeout_s = 12;
    int deep_timeout_s = 45;
    int cidx = 0;
    int s19_lid = 0;
    int sub_counter = 0;
    std::vector<LeafRecord> closed_leaves;

    bool try_cdcl_subcnf(const std::vector<int>& cube, int conf_lim, std::string& out_lrat_text, int& out_rup, int& out_del) {
        int prop_cnt = 0;
        int conf = bcp.propagate(cube, &prop_cnt);
        if (conf != 0) {
            out_lrat_text = bcp.emit_bcp_lrat(cube, conf);
            return verify_pure_rup_in_memory(*cnf, cube, out_lrat_text, out_rup, out_del);
        }
        std::vector<uint8_t> is_reason(cnf->m0 + 1, 0);
        for (int v : bcp.trail) {
            int r = bcp.reason[v];
            if (r >= 1 && r <= cnf->m0) is_reason[r] = 1;
        }
        std::vector<int> orig_cids;
        orig_cids.reserve(cnf->m0 / 2 + 1024);
        std::vector<int> v_to_small(cnf->nvars + 1, 0);
        std::vector<int> small_to_v(1, 0);
        auto touch_v = [&](int lit) {
            int v = lit > 0 ? lit : -lit;
            if (v_to_small[v] == 0) {
                v_to_small[v] = (int)small_to_v.size();
                small_to_v.push_back(v);
            }
        };
        for (int x : cube) touch_v(x);
        for (int cid = 1; cid <= cnf->m0; ++cid) {
            bool keep = (is_reason[cid] != 0);
            if (!keep) {
                bool sat = false;
                for (int lit : cnf->clauses[cid - 1]) {
                    int v = lit > 0 ? lit : -lit;
                    if (bcp.val[v] == (lit > 0 ? 1 : -1)) { sat = true; break; }
                }
                if (!sat) keep = true;
            }
            if (keep) {
                orig_cids.push_back(cid);
                for (int lit : cnf->clauses[cid - 1]) touch_v(lit);
            }
        }
        int n_sub = (int)small_to_v.size() - 1;
        int m_sub = (int)orig_cids.size();
        std::string base = shm_dir + "/w" + std::to_string(tid) + "_c" + std::to_string(cidx) + "_s" + std::to_string(s19_lid);
        std::string cnf_p = base + ".cnf";
        std::string drat_p = base + ".drat";
        std::string lrat_p = base + ".lrat";

        {
            std::ostringstream oss;
            oss << "p cnf " << n_sub << " " << (m_sub + (int)cube.size()) << "\n";
            for (int cid : orig_cids) {
                for (int lit : cnf->clauses[cid - 1]) {
                    int sv = v_to_small[lit > 0 ? lit : -lit];
                    oss << (lit > 0 ? sv : -sv) << ' ';
                }
                oss << "0\n";
            }
            for (int lit : cube) {
                int sv = v_to_small[lit > 0 ? lit : -lit];
                oss << (lit > 0 ? sv : -sv) << " 0\n";
            }
            std::ofstream f(cnf_p, std::ios::binary);
            std::string s = oss.str();
            f.write(s.data(), (std::streamsize)s.size());
        }

        std::string cmd1 = "cadical -q --unsat --no-binary --elim=false -c " + std::to_string(conf_lim) + " " + cnf_p + " " + drat_p + " >/dev/null 2>&1";
        int rc1 = std::system(cmd1.c_str());
        int exit1 = WIFEXITED(rc1) ? WEXITSTATUS(rc1) : -1;
        if (exit1 != 20) {
            std::remove(cnf_p.c_str());
            std::remove(drat_p.c_str());
            if (exit1 == 10) {
                std::cerr << "CRITICAL: SAT (exit 10) ON " << tag << " c=" << cidx << " s=" << s19_lid << "\n";
                std::exit(10);
            }
            return false;
        }
        std::string cmd2 = "./drat-trim " + cnf_p + " " + drat_p + " -U -L " + lrat_p + " >/dev/null 2>&1";
        int rc2 = std::system(cmd2.c_str());
        std::remove(cnf_p.c_str());
        std::remove(drat_p.c_str());
        if (!WIFEXITED(rc2) || WEXITSTATUS(rc2) != 0) {
            std::remove(lrat_p.c_str());
            return false;
        }

        int m_sub_tot = m_sub + (int)cube.size();
        int offset = cnf->m0 - m_sub;
        std::ifstream lin(lrat_p);
        std::ostringstream remapped;
        std::string ln;
        while (std::getline(lin, ln)) {
            if (ln.empty()) continue;
            std::stringstream ss(ln);
            int first_id = 0;
            if (!(ss >> first_id)) continue;
            std::string tok2;
            if (!(ss >> tok2)) continue;
            if (tok2 == "d") {
                int mp = (first_id <= m_sub_tot) ? (cnf->m0 + (int)cube.size()) : (first_id + offset);
                std::vector<int> kd;
                int d;
                while (ss >> d && d != 0) {
                    if (d > m_sub_tot) kd.push_back(d + offset);
                }
                if (!kd.empty()) {
                    remapped << mp << " d ";
                    for (int x : kd) remapped << x << ' ';
                    remapped << "0\n";
                }
                continue;
            }
            std::vector<int> lits;
            int x = std::atoi(tok2.c_str());
            if (x != 0) {
                lits.push_back(x);
                while (ss >> x && x != 0) lits.push_back(x);
            }
            std::vector<int> hints;
            while (ss >> x && x != 0) {
                if (x <= 0) { lin.close(); std::remove(lrat_p.c_str()); return false; }
                hints.push_back(x <= m_sub ? orig_cids[x - 1] : (x + offset));
            }
            remapped << (first_id + offset) << ' ';
            for (int l : lits) {
                int ov = small_to_v[l > 0 ? l : -l];
                remapped << (l > 0 ? ov : -ov) << ' ';
            }
            remapped << "0 ";
            for (int h : hints) remapped << h << ' ';
            remapped << "0\n";
        }
        lin.close();
        std::remove(lrat_p.c_str());
        out_lrat_text = remapped.str();
        return verify_pure_rup_in_memory(*cnf, cube, out_lrat_text, out_rup, out_del);
    }

    std::string save_leaf(const std::vector<int>& cube, const std::string& kind, const std::string& lrat_s, int rup_s, int del_s) {
        int idx = sub_counter++;
        char fname[512];
        std::snprintf(fname, sizeof(fname), "%s/%s_c%02d_s%04d_u%04d.lrat", out_lrat_dir.c_str(), tag.c_str(), cidx, s19_lid, idx);
        std::ofstream f(fname, std::ios::binary);
        f.write(lrat_s.data(), (std::streamsize)lrat_s.size());
        f.close();
        closed_leaves.push_back({cube, kind, fname, rup_s, del_s, lrat_s.size()});
        return std::string("[\"LEAF\",[") + join_ints(cube, ",") + "]]";
    }

    int pick_branch_var(const std::vector<int>& cube, int base_cnt, bool prefer_g0, int& out_forced) {
        std::vector<int8_t> base_val = bcp.val;
        std::vector<int> pool;
        if (prefer_g0) {
            for (int v : cnf->cands_g0) if (base_val[v] == 0) pool.push_back(v);
        }
        for (int v : cnf->cands_v0) {
            if (base_val[v] == 0) {
                pool.push_back(v);
                if (pool.size() >= 48) break;
            }
        }
        if (pool.empty()) {
            for (int v = 1; v <= 544; ++v) if (base_val[v] == 0) pool.push_back(v);
        }
        if (pool.empty()) return 0;
        out_forced = 0;
        int best_v = pool[0];
        long long best_sc = -1;
        std::vector<int> pr = cube;
        size_t lim = std::min<size_t>(pool.size(), 40);
        for (size_t i = 0; i < lim; ++i) {
            int v = pool[i];
            pr.push_back(v);
            int cp = 0;
            if (bcp.propagate(pr, &cp) != 0) { out_forced = v; return v; }
            pr.pop_back();
            pr.push_back(-v);
            int cn = 0;
            if (bcp.propagate(pr, &cn) != 0) { out_forced = v; return v; }
            pr.pop_back();
            long long dp = std::max(1, cp - base_cnt);
            long long dn = std::max(1, cn - base_cnt);
            long long sc = dp * dn * 1024LL + (dp + dn);
            if (sc > best_sc) { best_sc = sc; best_v = v; }
        }
        return best_v;
    }

    std::string solve_rec(const std::vector<int>& cube, int cur_d, int pre_target_d, bool prefer_g0) {
        int base_cnt = 0;
        int conf = bcp.propagate(cube, &base_cnt);
        if (conf != 0) {
            std::string lrat_s = bcp.emit_bcp_lrat(cube, conf);
            int rup_s = 0, del_s = 0;
            if (!verify_pure_rup_in_memory(*cnf, cube, lrat_s, rup_s, del_s)) {
                std::cerr << "BCP LRAT self-verify failed!\n";
                std::exit(9);
            }
            return save_leaf(cube, "BCP_UNSAT", lrat_s, rup_s, del_s);
        }
        int forced = 0;
        int bv = pick_branch_var(cube, base_cnt, prefer_g0, forced);
        if (forced != 0) {
            std::vector<int> cp = cube; cp.push_back(forced);
            std::vector<int> cn = cube; cn.push_back(-forced);
            std::string lj = solve_rec(cp, cur_d, pre_target_d, prefer_g0);
            std::string rj = solve_rec(cn, cur_d, pre_target_d, prefer_g0);
            return std::string("[\"SPLIT\",[") + join_ints(cube, ",") + "]," + std::to_string(forced) + "," + lj + "," + rj + "]";
        }
        if (cur_d >= pre_target_d) {
            int extra_d = cur_d - pre_target_d;
            int eff_d = (pre_target_d == 0) ? (4 + cur_d) : cur_d; int t_s = (eff_d <= 4) ? 55000 : ((eff_d == 5) ? 115000 : 350000);
            std::string lrat_s;
            int rup_s = 0, del_s = 0;
            if (try_cdcl_subcnf(cube, t_s, lrat_s, rup_s, del_s)) {
                return save_leaf(cube, "CDCL_DRAT_TRIM_LRAT", lrat_s, rup_s, del_s);
            }
        }
        if (bv == 0) {
            std::string lrat_s;
            int rup_s = 0, del_s = 0;
            if (!try_cdcl_subcnf(cube, 2000000, lrat_s, rup_s, del_s)) {
                std::cerr << "Exhausted branch vars without refutation!\n";
                std::exit(8);
            }
            return save_leaf(cube, "CDCL_DRAT_TRIM_LRAT", lrat_s, rup_s, del_s);
        }
        std::vector<int> cp = cube; cp.push_back(bv);
        std::vector<int> cn = cube; cn.push_back(-bv);
        std::string lj = solve_rec(cp, cur_d + 1, pre_target_d, prefer_g0);
        std::string rj = solve_rec(cn, cur_d + 1, pre_target_d, prefer_g0);
        return std::string("[\"SPLIT\",[") + join_ints(cube, ",") + "]," + std::to_string(bv) + "," + lj + "," + rj + "]";
    }
};

int main(int argc, char** argv) {
    if (argc < 8) {
        std::cerr << "Usage: fast_cnc_closer <cnf> <tag> <subleaves.tsv> <out_receipts_dir> <out_lrat_dir> <threads> <default_pre_depth> [prefer_g0_0_or_1] [only_cidx_or_-1]\n";
        return 2;
    }
    std::string cnf_p = argv[1];
    std::string tag = argv[2];
    std::string tsv_p = argv[3];
    std::string rec_dir = argv[4];
    std::string lrat_dir = argv[5];
    int nthreads = std::atoi(argv[6]);
    int default_pre_d = std::atoi(argv[7]);
    bool prefer_g0 = (argc >= 9) ? (std::atoi(argv[8]) != 0) : false;
    int only_cidx = (argc >= 10) ? std::atoi(argv[9]) : -1;

    fs::create_directories(rec_dir);
    fs::create_directories(lrat_dir);

    CnfData cnf;
    load_dimacs(cnf_p, cnf);
    std::cout << "[INIT] Loaded " << tag << " nvars=" << cnf.nvars << " m0=" << cnf.m0 << " threads=" << nthreads << std::endl;

    struct Job { int cidx; int lid; std::vector<int> cb; };
    std::vector<Job> jobs;
    {
        std::ifstream fin(tsv_p);
        std::string ln;
        while (std::getline(fin, ln)) {
            if (ln.empty()) continue;
            std::stringstream ss(ln);
            std::string c_s, l_s, st, cb_s, lp_s;
            std::getline(ss, c_s, '\t');
            std::getline(ss, l_s, '\t');
            std::getline(ss, st, '\t');
            std::getline(ss, cb_s, '\t');
            std::getline(ss, lp_s, '\t');
            if (st == "BCP_UNSAT" || st == "CDCL_DRAT_TRIM_LRAT") continue;
            int ci = std::atoi(c_s.c_str());
            int li = std::atoi(l_s.c_str());
            if (only_cidx != -1 && ci != only_cidx) continue;
            char rpath[512];
            std::snprintf(rpath, sizeof(rpath), "%s/%s_c%02d_s%04d.json", rec_dir.c_str(), tag.c_str(), ci, li);
            if (fs::exists(rpath) && fs::file_size(rpath) > 20) continue;
            jobs.push_back({ci, li, parse_csv(cb_s)});
        }
    }
    std::stable_sort(jobs.begin(), jobs.end(), [&](const Job& a, const Job& b) { bool av = ((tag == "saat17_p_5_4_4_3" && a.cidx == 4) || (tag == "saat17_p_5_5_3_3" && a.cidx == 6)); bool bv = ((tag == "saat17_p_5_4_4_3" && b.cidx == 4) || (tag == "saat17_p_5_5_3_3" && b.cidx == 6)); return av > bv; }); std::cout << "[QUEUE] " << tag << " pending open subleaves=" << jobs.size() << std::endl;
    if (jobs.empty()) return 0;

    std::atomic<size_t> next_idx{0};
    std::atomic<size_t> done_cnt{0};
    std::mutex io_mtx;
    auto t_global = std::chrono::steady_clock::now();

    auto worker_fn = [&](int tid) {
        WorkerCtx ctx;
        ctx.cnf = &cnf;
        ctx.bcp.init(cnf);
        ctx.tid = tid;
        ctx.tag = tag;
        ctx.out_lrat_dir = lrat_dir;
        ctx.shm_dir = "/dev/shm";
        while (true) {
            size_t j = next_idx.fetch_add(1);
            if (j >= jobs.size()) break;
            const auto& job = jobs[j];
            ctx.cidx = job.cidx;
            ctx.s19_lid = job.lid;
            ctx.sub_counter = 0;
            ctx.closed_leaves.clear();
            // If cube already has >= 28 literals AND includes v0 splits (e.g. 5443 c04, 5533 c06), pre_d = 0!
            bool already_v0 = ((tag == "saat17_p_5_4_4_3" && job.cidx == 4) || (tag == "saat17_p_5_5_3_3" && job.cidx == 6));
            int pre_d = already_v0 ? 0 : default_pre_d;
            auto t0 = std::chrono::steady_clock::now();
            std::string tree_json = ctx.solve_rec(job.cb, 0, pre_d, prefer_g0);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

            long long tot_rup = 0, tot_del = 0, tot_bytes = 0;
            int bcp_c = 0, cdcl_c = 0;
            for (const auto& lf : ctx.closed_leaves) {
                tot_rup += lf.rup_steps;
                tot_del += lf.del_steps;
                tot_bytes += (long long)lf.lrat_bytes;
                if (lf.kind == "BCP_UNSAT") bcp_c++; else cdcl_c++;
            }

            char rpath[512], tmppath[512];
            std::snprintf(rpath, sizeof(rpath), "%s/%s_c%02d_s%04d.json", rec_dir.c_str(), tag.c_str(), job.cidx, job.lid);
            std::snprintf(tmppath, sizeof(tmppath), "%s/.tmp_%s_c%02d_s%04d.json", rec_dir.c_str(), tag.c_str(), job.cidx, job.lid);
            {
                std::ofstream rf(tmppath);
                rf << "{\n";
                rf << "  \"tag\": \"" << tag << "\",\n";
                rf << "  \"parent_cube_idx\": " << job.cidx << ",\n";
                rf << "  \"saat19_subleaf_idx\": " << job.lid << ",\n";
                rf << "  \"base_cube\": [" << join_ints(job.cb, ",") << "],\n";
                rf << "  \"status\": \"CLOSED_PURE_RUP_LRAT\",\n";
                rf << "  \"sub_leaves_total\": " << ctx.closed_leaves.size() << ",\n";
                rf << "  \"sub_leaves_bcp\": " << bcp_c << ",\n";
                rf << "  \"sub_leaves_cdcl\": " << cdcl_c << ",\n";
                rf << "  \"rup_steps\": " << tot_rup << ",\n";
                rf << "  \"del_steps\": " << tot_del << ",\n";
                rf << "  \"rat_steps\": 0,\n";
                rf << "  \"lrat_bytes\": " << tot_bytes << ",\n";
                rf << "  \"elapsed_s\": " << std::fixed << std::setprecision(3) << dt << ",\n";
                rf << "  \"subtree\": " << tree_json << ",\n";
                rf << "  \"leaves\": [\n";
                for (size_t k = 0; k < ctx.closed_leaves.size(); ++k) {
                    const auto& lf = ctx.closed_leaves[k];
                    rf << "    {\"cube\":[" << join_ints(lf.cube, ",") << "],"
                       << "\"kind\":\"" << lf.kind << "\","
                       << "\"lrat_path\":\"" << lf.lrat_path << "\","
                       << "\"rup_steps\":" << lf.rup_steps << ","
                       << "\"del_steps\":" << lf.del_steps << ","
                       << "\"rat_steps\":0,"
                       << "\"lrat_bytes\":" << lf.lrat_bytes << "}"
                       << (k + 1 < ctx.closed_leaves.size() ? ",\n" : "\n");
                }
                rf << "  ]\n}\n";
                rf.close();
            }
            std::rename(tmppath, rpath);
            size_t d_now = done_cnt.fetch_add(1) + 1;
            double g_dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_global).count();
            {
                std::lock_guard<std::mutex> lk(io_mtx);
                std::cout << "[CLOSED " << d_now << "/" << jobs.size() << "] "
                          << tag << " c" << std::setw(2) << std::setfill('0') << job.cidx
                          << "_s" << std::setw(4) << std::setfill('0') << job.lid
                          << " leaves=" << ctx.closed_leaves.size()
                          << " (bcp=" << bcp_c << ",cdcl=" << cdcl_c << ")"
                          << " rup=" << tot_rup << " rat=0"
                          << " dt=" << std::fixed << std::setprecision(2) << dt << "s"
                          << " wall=" << std::fixed << std::setprecision(1) << g_dt << "s"
                          << std::endl;
            }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < nthreads; ++t) pool.emplace_back(worker_fn, t);
    for (auto& th : pool) th.join();
    double tot_wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_global).count();
    std::cout << "[ALL_DONE] " << tag << " closed=" << jobs.size() << " wall=" << tot_wall << "s" << std::endl;
    return 0;
}
