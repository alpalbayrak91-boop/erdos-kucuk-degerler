#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Warm-started Kernelized ARW-Tabu + Pocket-MaxIS Polish from n17=346 and n18=556!
static inline uint32_t rev_bits(uint32_t x, int n) {
    uint32_t r = 0;
    for (int i = 0; i < n; ++i) r = (r << 1) | ((x >> i) & 1u);
    return r;
}
static inline vector<uint32_t> d2_shadows(uint32_t x, int n) {
    vector<uint32_t> out; out.reserve(n * (n - 1) / 2);
    for (int i = 0; i < n; ++i) {
        uint32_t s1 = (x & ((1u << i) - 1u)) | ((x >> (i + 1)) << i);
        for (int j = i; j < n - 1; ++j) {
            out.push_back((s1 & ((1u << j) - 1u)) | ((s1 >> (j + 1)) << j));
        }
    }
    sort(out.begin(), out.end());
    out.erase(unique(out.begin(), out.end()), out.end());
    return out;
}
static vector<uint32_t> load_json_words(const string& path, int n) {
    ifstream f(path); if (!f) return {};
    string c((istreambuf_iterator<char>(f)), istreambuf_iterator<char>());
    vector<uint32_t> out;
    for (size_t i = 0; i < c.size(); ++i) if (c[i] == '"') {
        size_t j = c.find('"', i + 1);
        if (j != string::npos && (int)(j - i - 1) == n) {
            bool ok = true; uint32_t v = 0;
            for (size_t k = i + 1; k < j; ++k) {
                if (c[k] == '0') v <<= 1;
                else if (c[k] == '1') v = (v << 1) | 1u;
                else { ok = false; break; }
            }
            if (ok) out.push_back(v);
        }
        if (j != string::npos) i = j;
    }
    return out;
}
static void verify_and_save(int n, const vector<uint32_t>& w_in, const string& dir) {
    vector<uint32_t> w = w_in; sort(w.begin(), w.end()); w.erase(unique(w.begin(), w.end()), w.end());
    assert(w.size() == w_in.size());
    vector<int> own(1 << (n - 2), -1);
    for (size_t i = 0; i < w.size(); ++i) for (uint32_t s : d2_shadows(w[i], n)) {
        assert(own[s] == -1); own[s] = (int)i;
    }
    ofstream f(dir + "/delcode_n" + to_string(n) + "_" + to_string(w.size()) + ".json");
    f << "{\n  \"n\": " << n << ",\n  \"words\": [\n";
    for (size_t i = 0; i < w.size(); ++i) {
        string bs(n, '0');
        for (int b = 0; b < n; ++b) if ((w[i] >> (n - 1 - b)) & 1u) bs[b] = '1';
        f << "    \"" << bs << "\"" << (i + 1 < w.size() ? "," : "") << "\n";
    }
    f << "  ]\n}\n";
}

struct ExplicitGraph {
    int n, N;
    vector<int> weight;
    vector<vector<uint32_t>> members;
    vector<vector<int>> adj;
};

static ExplicitGraph build_comp_graph(int n) {
    uint32_t V = 1u << n, mask_n = V - 1u;
    int n2 = n - 2; uint32_t mask_s = (1u << n2) - 1u;
    unordered_map<uint32_t, vector<uint32_t>> groups; groups.reserve(V);
    for (uint32_t x = 0; x < V; ++x) groups[min(x, x ^ mask_n)].push_back(x);
    vector<int> sh_id(1 << n2, -1); int scnt = 0;
    for (uint32_t s = 0; s < (1u << n2); ++s) {
        uint32_t cs = min(s, s ^ mask_s);
        if (sh_id[cs] == -1) sh_id[cs] = scnt++;
        sh_id[s] = sh_id[cs];
    }
    vector<uint32_t> keys; for (auto& kv : groups) keys.push_back(kv.first); sort(keys.begin(), keys.end());
    ExplicitGraph G; G.n = n;
    vector<vector<int>> sh_orbs(scnt), orb_sh;
    for (uint32_t k : keys) {
        auto& mem = groups[k]; sort(mem.begin(), mem.end());
        vector<uint32_t> seen;
        for (uint32_t x : mem) for (uint32_t s : d2_shadows(x, n)) seen.push_back(s);
        sort(seen.begin(), seen.end());
        bool ok = true;
        for (size_t i = 1; i < seen.size(); ++i) if (seen[i] == seen[i-1]) { ok = false; break; }
        if (!ok) continue;
        int id = (int)G.weight.size();
        G.weight.push_back((int)mem.size()); G.members.push_back(mem);
        vector<int> csh; for (uint32_t s : seen) csh.push_back(sh_id[s]);
        sort(csh.begin(), csh.end()); csh.erase(unique(csh.begin(), csh.end()), csh.end());
        for (int s : csh) sh_orbs[s].push_back(id);
        orb_sh.push_back(move(csh));
    }
    G.N = (int)G.weight.size(); G.adj.resize(G.N);
    #pragma omp parallel for schedule(dynamic, 128)
    for (int u = 0; u < G.N; ++u) {
        vector<int> nb;
        for (int s : orb_sh[u]) for (int v : sh_orbs[s]) if (v != u) nb.push_back(v);
        sort(nb.begin(), nb.end()); nb.erase(unique(nb.begin(), nb.end()), nb.end());
        G.adj[u] = move(nb);
    }
    return G;
}

static vector<uint32_t> polish_comp(const ExplicitGraph& G, const vector<uint32_t>& warm, double secs, uint64_t seed) {
    mt19937_64 rng(seed);
    int N = G.N;
    vector<uint8_t> in_sol(N, 0);
    vector<int> loss_w(N, 0);
    vector<long long> tabu(N, 0);
    int cur_w = 0;
    auto add_u = [&](int u) { in_sol[u] = 1; cur_w += G.weight[u]; for (int v : G.adj[u]) loss_w[v] += G.weight[u]; };
    auto rem_u = [&](int u) { in_sol[u] = 0; cur_w -= G.weight[u]; for (int v : G.adj[u]) loss_w[v] -= G.weight[u]; };
    unordered_set<uint32_t> ws(warm.begin(), warm.end());
    for (int u = 0; u < N; ++u) {
        bool ok = true; for (uint32_t x : G.members[u]) if (!ws.count(x)) { ok = false; break; }
        if (ok && loss_w[u] == 0) add_u(u);
    }
    int best_w = cur_w; vector<uint8_t> best_sol = in_sol;
    auto t0 = chrono::steady_clock::now();
    long long step = 0, last_imp = 0;
    vector<int> cands, free_c;
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs) {
        ++step;
        while (true) {
            free_c.clear();
            for (int u = 0; u < N; ++u) if (!in_sol[u] && loss_w[u] == 0 && (tabu[u] <= step || cur_w + G.weight[u] > best_w)) free_c.push_back(u);
            if (free_c.empty()) break;
            add_u(free_c[rng() % free_c.size()]);
        }
        if (cur_w > best_w) { best_w = cur_w; best_sol = in_sol; last_imp = step; }
        cands.clear(); int best_d = -999;
        for (int u = 0; u < N; ++u) {
            if (in_sol[u]) continue;
            int d = G.weight[u] - loss_w[u];
            if (d < -2) continue;
            if (tabu[u] > step && cur_w + d <= best_w) continue;
            if (d > best_d) { best_d = d; cands.assign(1, u); }
            else if (d == best_d) cands.push_back(u);
        }
        if (cands.empty() || cur_w < best_w - 6 || (step - last_imp > 8000)) {
            fill(in_sol.begin(), in_sol.end(), 0); fill(loss_w.begin(), loss_w.end(), 0); cur_w = 0;
            vector<int> sv; for (int u = 0; u < N; ++u) if (best_sol[u]) { add_u(u); sv.push_back(u); }
            shuffle(sv.begin(), sv.end(), rng);
            int k = 2 + (int)(rng() % 3);
            for (int i = 0; i < min(k, (int)sv.size()); ++i) { rem_u(sv[i]); tabu[sv[i]] = step + 15 + (rng() % 20); }
            last_imp = step;
            continue;
        }
        int u = cands[rng() % cands.size()];
        vector<int> tr; for (int v : G.adj[u]) if (in_sol[v]) tr.push_back(v);
        for (int v : tr) { rem_u(v); tabu[v] = step + 8 + (rng() % 14); }
        add_u(u);
    }
    vector<uint32_t> out;
    for (int u = 0; u < N; ++u) if (best_sol[u]) for (uint32_t x : G.members[u]) out.push_back(x);
    return out;
}

int main() {
    string dir = "/home/alp/workspace/alplab-2026-frontier-math/delcodes_out";
    int th = omp_get_max_threads();
    for (auto [n, seed_f] : vector<pair<int, string>>{{17, dir + "/delcode_n17_346.json"}, {18, dir + "/delcode_n18_556.json"}}) {
        auto warm = load_json_words(seed_f, n);
        auto G = build_comp_graph(n);
        cout << "Warm COMP polish n=" << n << " start=" << warm.size() << " N=" << G.N << "\n" << flush;
        vector<vector<uint32_t>> sols(th);
        #pragma omp parallel for schedule(static, 1)
        for (int t = 0; t < th; ++t) sols[t] = polish_comp(G, warm, 55.0, 20261201ULL + 991ULL*t + n);
        sort(sols.begin(), sols.end(), [](const auto& a, const auto& b){ return a.size() > b.size(); });
        cout << "*** [Warm COMP Final n=" << n << "] size = " << sols[0].size() << " ***\n" << flush;
        verify_and_save(n, sols[0], dir);
    }
    return 0;
}
