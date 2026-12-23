#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

struct Bit192 {
    uint64_t w[3];
    Bit192() { w[0]=w[1]=w[2]=0; }
    inline void set(int i) { w[i>>6] |= (1ULL << (i&63)); }
    inline void clear(int i) { w[i>>6] &= ~(1ULL << (i&63)); }
    inline bool test(int i) const { return (w[i>>6] >> (i&63)) & 1ULL; }
    inline bool any() const { return (w[0]|w[1]|w[2]) != 0; }
    inline int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]);
    }
    inline int first_bit() const {
        if (w[0]) return __builtin_ctzll(w[0]);
        if (w[1]) return 64 + __builtin_ctzll(w[1]);
        if (w[2]) return 128 + __builtin_ctzll(w[2]);
        return -1;
    }
    inline Bit192 operator&(const Bit192& o) const {
        Bit192 r; r.w[0]=w[0]&o.w[0]; r.w[1]=w[1]&o.w[1]; r.w[2]=w[2]&o.w[2]; return r;
    }
    inline Bit192 andnot(const Bit192& o) const {
        Bit192 r; r.w[0]=w[0]&~o.w[0]; r.w[1]=w[1]&~o.w[1]; r.w[2]=w[2]&~o.w[2]; return r;
    }
};

constexpr int M = 11;
constexpr int NT = 165;
constexpr int N5 = 462;
constexpr int N6 = 462;

int tri_id[M][M][M], edge_id[M][M];
struct PairET { uint8_t e; uint8_t t; };
PairET five_sets[N5][10];
struct PairTT { uint8_t a; uint8_t b; };
PairTT six_sets[N6][10];
struct DisjEntry { uint8_t comp; uint16_t sid; };
DisjEntry tri_disj[NT][56];

void precompute() {
    int eid = 0;
    memset(edge_id, -1, sizeof(edge_id));
    for (int i = 0; i < M; i++)
        for (int j = i+1; j < M; j++)
            edge_id[i][j] = edge_id[j][i] = eid++;
    int tid = 0;
    for (int i = 0; i < M; i++)
        for (int j = i+1; j < M; j++)
            for (int k = j+1; k < M; k++)
                tri_id[i][j][k] = tid++;
    int f5 = 0, v[6];
    for (v[0]=0; v[0]<M; v[0]++)
    for (v[1]=v[0]+1; v[1]<M; v[1]++)
    for (v[2]=v[1]+1; v[2]<M; v[2]++)
    for (v[3]=v[2]+1; v[3]<M; v[3]++)
    for (v[4]=v[3]+1; v[4]<M; v[4]++) {
        int idx = 0;
        for (int i = 0; i < 5; i++)
            for (int j = i+1; j < 5; j++) {
                int e = edge_id[v[i]][v[j]];
                int r[3], rc=0;
                for (int q=0; q<5; q++) if (q!=i && q!=j) r[rc++] = v[q];
                five_sets[f5][idx++] = {(uint8_t)e, (uint8_t)tri_id[r[0]][r[1]][r[2]]};
            }
        f5++;
    }
    int f6 = 0, dcnt[NT] = {0};
    for (v[0]=0; v[0]<M; v[0]++)
    for (v[1]=v[0]+1; v[1]<M; v[1]++)
    for (v[2]=v[1]+1; v[2]<M; v[2]++)
    for (v[3]=v[2]+1; v[3]<M; v[3]++)
    for (v[4]=v[3]+1; v[4]<M; v[4]++)
    for (v[5]=v[4]+1; v[5]<M; v[5]++) {
        int idx = 0;
        for (int i = 1; i < 6; i++)
            for (int j = i+1; j < 6; j++) {
                int a = tri_id[v[0]][v[i]][v[j]];
                int r[3], rc=0;
                for (int q=1; q<6; q++) if (q!=i && q!=j) r[rc++] = v[q];
                int b = tri_id[r[0]][r[1]][r[2]];
                six_sets[f6][idx++] = {(uint8_t)a, (uint8_t)b};
                tri_disj[a][dcnt[a]++] = {(uint8_t)b, (uint16_t)f6};
                tri_disj[b][dcnt[b]++] = {(uint8_t)a, (uint16_t)f6};
            }
        f6++;
    }
}

uint64_t decode_g6_edges(const string& s) {
    uint64_t mask = 0;
    int bit_idx = 0, cur_byte = 0, pos = 1;
    for (int j = 1; j < M; j++)
        for (int i = 0; i < j; i++) {
            if (bit_idx == 0) { cur_byte = (s[pos++] - 63); bit_idx = 6; }
            bit_idx--;
            if ((cur_byte >> bit_idx) & 1) mask |= (1ULL << edge_id[i][j]);
        }
    return mask;
}

struct Solver {
    Bit192 non_adj[NT]; // permuted indices 0..164 sorted by increasing degree in non_adj
    int perm[NT], inv[NT];
    int target;
    uint64_t nodes = 0, max_nodes = 0;
    int status = 0; // 0=UNSAT, 1=SAT, 2=ABORT
    Bit192 cur;
    uint8_t six_used[N6];

    int color_sort(Bit192 P, uint8_t* order, uint8_t* colors) {
        int k = 0, c = 0;
        while (P.any()) {
            c++;
            Bit192 Q = P;
            while (Q.any()) {
                int v = Q.first_bit();
                P.clear(v);
                Q.clear(v);
                Q = Q.andnot(non_adj[v]);
                order[k] = (uint8_t)v;
                colors[k] = (uint8_t)c;
                k++;
            }
        }
        return k;
    }

    void dfs(Bit192 P, int depth) {
        if (status) return;
        nodes++;
        if (max_nodes && nodes >= max_nodes) { status = 2; return; }
        if (depth + P.popcount() < target) return;
        uint8_t order[NT], colors[NT];
        int k = color_sort(P, order, colors);
        for (int i = k - 1; i >= 0; i--) {
            if (depth + colors[i] < target) return;
            int pv = order[i];
            int orig_v = perm[pv];
            P.clear(pv);
            if (depth + 1 >= target) { status = 1; return; }
            Bit192 nextP = P & non_adj[pv];
            if (depth + 1 + nextP.popcount() < target) continue;
            uint16_t newly_sat[56];
            int n_sat = 0;
            bool ok = true;
            for (int d = 0; d < 56; d++) {
                int orig_comp = tri_disj[orig_v][d].comp;
                int pcomp = inv[orig_comp];
                uint16_t sid = tri_disj[orig_v][d].sid;
                if (six_used[sid]) {
                    if (cur.test(pcomp)) { ok = false; break; }
                    nextP.clear(pcomp);
                } else if (cur.test(pcomp)) {
                    newly_sat[n_sat++] = sid;
                }
            }
            if (!ok) continue;
            cur.set(pv);
            for (int s = 0; s < n_sat; s++) {
                uint16_t sid = newly_sat[s];
                six_used[sid]++;
                for (int p = 0; p < 10; p++) {
                    int pa = inv[six_sets[sid][p].a];
                    int pb = inv[six_sets[sid][p].b];
                    if (cur.test(pa) && cur.test(pb)) {
                        if (pa != pv && pb != pv) { ok = false; break; }
                    } else if (cur.test(pa)) {
                        nextP.clear(pb);
                    } else if (cur.test(pb)) {
                        nextP.clear(pa);
                    }
                }
                if (!ok) break;
            }
            if (ok && depth + 1 + nextP.popcount() >= target) {
                dfs(nextP, depth + 1);
            }
            for (int s = 0; s < n_sat; s++) six_used[newly_sat[s]]--;
            cur.clear(pv);
            if (status) return;
        }
    }

    int run(uint64_t L_mask, int tgt, uint64_t cap) {
        target = tgt; max_nodes = cap;
        nodes = 0; status = 0;
        cur = Bit192();
        memset(six_used, 0, sizeof(six_used));
        Bit192 raw_non_adj[NT], all_t;
        for (int i = 0; i < NT; i++) all_t.set(i);
        for (int i = 0; i < NT; i++) { raw_non_adj[i] = all_t; raw_non_adj[i].clear(i); }
        for (int f = 0; f < N5; f++) {
            uint8_t hit[10]; int hc = 0;
            for (int k = 0; k < 10; k++)
                if ((L_mask >> five_sets[f][k].e) & 1ULL) hit[hc++] = five_sets[f][k].t;
            for (int i = 0; i < hc; i++)
                for (int j = i+1; j < hc; j++) {
                    raw_non_adj[hit[i]].clear(hit[j]);
                    raw_non_adj[hit[j]].clear(hit[i]);
                }
        }
        // Sort vertices by DECREASING degree in raw_non_adj (so high-degree in clique graph first -> tight coloring)
        // Wait: in Tomita MCQ, sorting by DECREASING degree in clique graph (non_adj) gives tightest color classes!
        int deg[NT];
        for (int i = 0; i < NT; i++) { perm[i] = i; deg[i] = raw_non_adj[i].popcount(); }
        sort(perm, perm + NT, [&](int a, int b){ return deg[a] > deg[b]; });
        for (int i = 0; i < NT; i++) inv[perm[i]] = i;
        for (int i = 0; i < NT; i++) {
            non_adj[i] = Bit192();
            Bit192 r = raw_non_adj[perm[i]];
            while (r.any()) {
                int u = r.first_bit(); r.clear(u);
                non_adj[i].set(inv[u]);
            }
        }
        dfs(all_t, 0);
        return status;
    }
};

int main(int argc, char** argv) {
    if (argc < 3) { cerr << "Usage: " << argv[0] << " <target> <max_nodes> [surv_file]\n"; return 1; }
    int target = atoi(argv[1]);
    uint64_t cap = strtoull(argv[2], nullptr, 10);
    string surv_path = (argc >= 4) ? argv[3] : "";
    precompute();
    vector<string> graphs;
    string line;
    while (getline(cin, line)) if (!line.empty()) graphs.push_back(line);
    int N = graphs.size();
    atomic<int> sat_cnt{0}, abort_cnt{0};
    atomic<uint64_t> total_nodes{0};
    vector<string> survs;
    double t0 = omp_get_wtime();
    #pragma omp parallel
    {
        Solver sol;
        vector<string> local_survs;
        #pragma omp for schedule(dynamic, 32)
        for (int i = 0; i < N; i++) {
            int st = sol.run(decode_g6_edges(graphs[i]), target, cap);
            total_nodes += sol.nodes;
            if (st == 1) {
                sat_cnt++;
                #pragma omp critical
                cout << "SAT " << graphs[i] << endl;
            } else if (st == 2) {
                abort_cnt++;
                local_survs.push_back(graphs[i]);
            }
        }
        #pragma omp critical
        survs.insert(survs.end(), local_survs.begin(), local_survs.end());
    }
    double dt = omp_get_wtime() - t0;
    if (!surv_path.empty()) {
        ofstream ofs(surv_path);
        for (auto& g : survs) ofs << g << "\n";
    }
    cout << "DONE N=" << N << " target=" << target << " cap=" << cap
         << " SAT=" << sat_cnt.load() << " UNSAT=" << (N - sat_cnt.load() - abort_cnt.load())
         << " ABORT=" << abort_cnt.load() << " nodes=" << total_nodes.load()
         << " time=" << fixed << setprecision(3) << dt << "s\n";
    return 0;
}
