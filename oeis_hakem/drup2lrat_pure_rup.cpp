#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <cstdint>

using namespace std;

struct Clause { int id; vector<int> lits; bool active; };
struct Step { int id; vector<int> lits; vector<int> hints; };
static inline int lit2idx(int lit) { return lit > 0 ? (2 * lit) : (2 * (-lit) + 1); }

int main(int argc, char** argv) {
    if (argc < 4) { cerr << "Usage: drup2lrat <cnf> <drup> <out_lrat>\n"; return 2; }
    ifstream fc(argv[1]);
    if (!fc) { cerr << "Cannot open CNF\n"; return 2; }
    int nvars = 0, orig_count = 0;
    vector<Clause> clauses; clauses.push_back({0, {}, false});
    string line;
    while (getline(fc, line)) {
        if (line.empty() || line[0] == 'c') continue;
        if (line[0] == 'p') { string p, fmt; int nc; istringstream iss(line); iss >> p >> fmt >> nvars >> nc; continue; }
        istringstream iss(line); int x; vector<int> lits;
        while (iss >> x && x != 0) { if (abs(x) > nvars) nvars = abs(x); lits.push_back(x); }
        sort(lits.begin(), lits.end()); lits.erase(unique(lits.begin(), lits.end()), lits.end());
        orig_count++; clauses.push_back({orig_count, lits, true});
    }
    fc.close();
    vector<vector<int>> watches(2 * nvars + 4);
    vector<int> unit_clauses;
    auto make_key = [](vector<int> v) {
        sort(v.begin(), v.end()); string s; s.reserve(v.size() * 6);
        for (int x : v) { s += to_string(x); s.push_back(' '); } return s;
    };
    unordered_map<string, vector<int>> clause_map;
    auto register_clause = [&](int cid) {
        auto& lits = clauses[cid].lits;
        for (int x : lits) if (abs(x) > nvars) { nvars = abs(x); watches.resize(2 * nvars + 4); }
        if (lits.size() == 1) unit_clauses.push_back(cid);
        else if (lits.size() >= 2) { watches[lit2idx(lits[0])].push_back(cid); watches[lit2idx(lits[1])].push_back(cid); }
        clause_map[make_key(lits)].push_back(cid);
    };
    for (int i = 1; i <= orig_count; i++) register_clause(i);
    vector<int8_t> val(nvars + 2, 0); vector<int> reason(nvars + 2, 0), trail; trail.reserve(nvars + 2);
    auto lit_val = [&](int lit) -> int8_t { int v = abs(lit); return (v >= (int)val.size()) ? 0 : (lit > 0 ? val[v] : -val[v]); };
    auto assign = [&](int lit, int r) {
        int v = abs(lit); if (v >= (int)val.size()) { val.resize(v + 2, 0); reason.resize(v + 2, 0); }
        val[v] = (lit > 0 ? 1 : -1); reason[v] = r; trail.push_back(lit);
    };
    auto propagate = [&]() -> int {
        for (int cid : unit_clauses) {
            if (!clauses[cid].active) continue;
            int lit = clauses[cid].lits[0]; int8_t lv = lit_val(lit);
            if (lv == -1) return cid; if (lv == 0) assign(lit, cid);
        }
        size_t qhead = 0;
        while (qhead < trail.size()) {
            int p = trail[qhead++], neg_p = -p;
            auto& ws = watches[lit2idx(neg_p)]; size_t j = 0;
            for (size_t i = 0; i < ws.size(); i++) {
                int cid = ws[i]; if (!clauses[cid].active) continue;
                auto& lits = clauses[cid].lits;
                if (lits[0] == neg_p) swap(lits[0], lits[1]);
                if (lit_val(lits[0]) == 1) { ws[j++] = cid; continue; }
                bool found = false;
                for (size_t k = 2; k < lits.size(); k++) if (lit_val(lits[k]) != -1) { swap(lits[1], lits[k]); watches[lit2idx(lits[1])].push_back(cid); found = true; break; }
                if (found) continue;
                ws[j++] = cid;
                int8_t lv0 = lit_val(lits[0]);
                if (lv0 == -1) { for (size_t rem = i + 1; rem < ws.size(); rem++) ws[j++] = ws[rem]; ws.resize(j); return cid; }
                else if (lv0 == 0) assign(lits[0], cid);
            }
            ws.resize(j);
        }
        return 0;
    };
    auto unassign_all = [&]() { for (int lit : trail) { val[abs(lit)] = 0; reason[abs(lit)] = 0; } trail.clear(); };
    vector<int> mark_var; int mark_epoch = 0;
    auto extract_hints = [&](int confl_cid) -> vector<int> {
        mark_epoch++; if ((int)mark_var.size() < nvars + 2) mark_var.resize(nvars + 2, 0);
        vector<int> st;
        for (int lit : clauses[confl_cid].lits) { int v = abs(lit); if (reason[v] != 0 && mark_var[v] != mark_epoch) { mark_var[v] = mark_epoch; st.push_back(v); } }
        for (size_t h = 0; h < st.size(); h++) {
            int v = st[h], rcid = reason[v];
            for (int lit : clauses[rcid].lits) { int u = abs(lit); if (u != v && reason[u] != 0 && mark_var[u] != mark_epoch) { mark_var[u] = mark_epoch; st.push_back(u); } }
        }
        vector<int> hints;
        for (int lit : trail) { int v = abs(lit); if (mark_var[v] == mark_epoch && reason[v] != 0) hints.push_back(reason[v]); }
        hints.push_back(confl_cid); return hints;
    };
    ifstream fd(argv[2]); if (!fd) { cerr << "Cannot open DRUP\n"; return 2; }
    vector<Step> steps; bool derived_empty = false; int line_no = 0;
    while (getline(fd, line)) {
        line_no++; if (line.empty()) continue;
        istringstream iss(line); string tok; iss >> tok; if (tok.empty()) continue;
        if (tok == "d") {
            vector<int> lits; int x; while (iss >> x && x != 0) lits.push_back(x);
            sort(lits.begin(), lits.end()); lits.erase(unique(lits.begin(), lits.end()), lits.end());
            auto it = clause_map.find(make_key(lits));
            if (it != clause_map.end() && !it->second.empty()) { int cid = it->second.back(); it->second.pop_back(); clauses[cid].active = false; }
            continue;
        }
        vector<int> lits; int x = stoi(tok); if (x != 0) { lits.push_back(x); while (iss >> x && x != 0) lits.push_back(x); }
        sort(lits.begin(), lits.end()); lits.erase(unique(lits.begin(), lits.end()), lits.end());
        bool taut = false;
        for (int lit : lits) if (abs(lit) > nvars) { nvars = abs(lit); watches.resize(2 * nvars + 4); val.resize(nvars + 2, 0); reason.resize(nvars + 2, 0); }
        for (int lit : lits) { int8_t lv = lit_val(-lit); if (lv == -1) { taut = true; break; } if (lv == 0) assign(-lit, 0); }
        if (taut) { unassign_all(); continue; }
        int confl = propagate();
        if (confl == 0) { cerr << "PURE-RUP FAILED at line " << line_no << "\n"; unassign_all(); return 1; }
        vector<int> hints = extract_hints(confl); unassign_all();
        int new_id = (int)clauses.size(); clauses.push_back({new_id, lits, true}); register_clause(new_id);
        steps.push_back({new_id, lits, hints});
        if (lits.empty()) { derived_empty = true; break; }
    }
    fd.close(); if (!derived_empty) return 1;
    vector<bool> needed(clauses.size(), false); needed[steps.back().id] = true;
    for (int i = (int)steps.size() - 1; i >= 0; i--) if (needed[steps[i].id]) for (int h : steps[i].hints) needed[h] = true;
    vector<int> id_map(clauses.size(), 0); for (int i = 1; i <= orig_count; i++) id_map[i] = i;
    int next_out_id = orig_count; ofstream fo(argv[3]); int kept = 0;
    for (auto& st : steps) {
        if (!needed[st.id]) continue;
        next_out_id++; id_map[st.id] = next_out_id;
        fo << next_out_id; for (int lit : st.lits) fo << ' ' << lit; fo << " 0";
        for (int h : st.hints) fo << ' ' << id_map[h]; fo << " 0\n"; kept++;
    }
    fo.close();
    cout << "OK orig=" << orig_count << " raw_steps=" << steps.size() << " kept_lrat_steps=" << kept << " final_id=" << next_out_id << "\n";
    return 0;
}
