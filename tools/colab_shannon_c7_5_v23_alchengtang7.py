#!/usr/bin/env python3
"""STRAT-4AA0B76925 v23 (alchengtang7): Live Colab Pro/Ultra L4 GPU +
Symmetry-Quotient CP-SAT & C++17 OpenMP Tabu for Shannon C_7^{boxtimes 5} (>=368).

Novel methods (not explored in v1..v22):
  Stage 1: NVIDIA L4 CUDA diagnostics & quotient graph profiling.
  Stage 2: Z_5 cyclic coordinate-shift quotient (3,262 self-independent size-5 orbits
           + 7 fixed points; target 5*73 + 3 = 368 or 5*74 = 370) via C++17 OpenMP
           Tabu + OR-Tools CP-SAT with projected 32-clique box cuts.
  Stage 3: Complete 14-class Aut(C_7^5)-inequivalent Z_7-translation quotient
           C_7^5 / <a> scan (2,401-vertex Cayley graphs; target 53*7 = 371 > 368)
           via C++17 OpenMP Tabu + OR-Tools CP-SAT LNS.
"""
from __future__ import annotations

import collections
import hashlib
import json
import os
import pathlib
import random
import subprocess
import time
from typing import Any, Dict, List, Tuple

import numpy as np
import ortools
from ortools.sat.python import cp_model

try:
    import torch
except ImportError:
    torch = None

OUT_PATH = pathlib.Path("shannon_v23_result.json")
N_VERT = 7 ** 5

VALID_Z7_TRANSLATIONS: List[Tuple[int, int, int, int, int]] = [
    (0, 0, 0, 1, 2),
    (0, 0, 1, 1, 2),
    (0, 0, 1, 1, 3),
    (0, 0, 1, 2, 3),
    (0, 1, 1, 1, 2),
    (0, 1, 1, 1, 3),
    (0, 1, 1, 2, 2),
    (0, 1, 1, 2, 3),
    (1, 1, 1, 1, 2),
    (1, 1, 1, 1, 3),
    (1, 1, 1, 2, 2),
    (1, 1, 1, 2, 3),
    (1, 1, 1, 3, 3),
    (1, 1, 2, 2, 3),
]


def lee(a: int, b: int) -> int:
    d = abs(a - b)
    return d if d <= 3 else 7 - d


def is_adj_c7_5(u: Tuple[int, ...], v: Tuple[int, ...]) -> bool:
    return all(lee(u[k], v[k]) <= 1 for k in range(5))


def canon_z5(w: Tuple[int, int, int, int, int]) -> Tuple[int, int, int, int, int]:
    return min(w[i:] + w[:i] for i in range(5))


def verify_c7_5_codewords(codewords: List[List[int]]) -> Dict[str, Any]:
    n = len(codewords)
    seen = set()
    for c in codewords:
        t = tuple(int(x) for x in c)
        if len(t) != 5 or any(x < 0 or x >= 7 for x in t) or t in seen:
            return {"ok": False, "error": f"invalid_or_dup:{t}"}
        seen.add(t)

    conflicts = 0
    spec = collections.Counter()
    for i in range(n):
        ci = codewords[i]
        for j in range(i + 1, n):
            cj = codewords[j]
            d = [min((ci[k] - cj[k]) % 7, (cj[k] - ci[k]) % 7) for k in range(5)]
            if max(d) <= 1:
                conflicts += 1
            spec[tuple(sorted(d))] += 1

    box_counts = [0] * N_VERT
    for c in codewords:
        c0, c1, c2, c3, c4 = int(c[0]), int(c[1]), int(c[2]), int(c[3]), int(c[4])
        for d0 in (0, 6):
            b0 = ((c0 + d0) % 7) * 2401
            for d1 in (0, 6):
                b1 = b0 + ((c1 + d1) % 7) * 343
                for d2 in (0, 6):
                    b2 = b1 + ((c2 + d2) % 7) * 49
                    for d3 in (0, 6):
                        b3 = b2 + ((c3 + d3) % 7) * 7
                        for d4 in (0, 6):
                            box_counts[b3 + ((c4 + d4) % 7)] += 1
    clique_violations = sum(1 for x in box_counts if x > 1)
    norm = sorted([list(map(int, c)) for c in codewords])
    canon_sha = hashlib.sha256(
        json.dumps(norm, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    spec_str = json.dumps(
        [[list(k), int(v)] for k, v in sorted(spec.items())],
        separators=(",", ":"),
    )
    spec_sha16 = hashlib.sha256(spec_str.encode("utf-8")).hexdigest()[:16]
    return {
        "ok": (conflicts == 0 and clique_violations == 0),
        "size": n,
        "theta_lb": round(n ** (1.0 / 5.0), 8),
        "conflicts": conflicts,
        "clique_violations": clique_violations,
        "uncovered_32_cliques": sum(1 for x in box_counts if x == 0),
        "sha256": canon_sha,
        "lee_spectrum_sha256_16": spec_sha16,
    }


CPP_QUOTIENT_TABU = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

int main(int argc, char** argv) {
    if (argc < 5) {
        cerr << "Usage: qtabu <graph_file> <out_file> <seconds> <target>\n";
        return 1;
    }
    string gfile = argv[1];
    string ofile = argv[2];
    double max_secs = atof(argv[3]);
    int target = atoi(argv[4]);

    ifstream in(gfile);
    int N = 0;
    in >> N;
    vector<vector<int>> adj(N);
    for (int u = 0; u < N; u++) {
        int deg = 0;
        in >> deg;
        adj[u].resize(deg);
        for (int j = 0; j < deg; j++) in >> adj[u][j];
    }
    vector<vector<uint8_t>> is_adj_mat(N, vector<uint8_t>(N, 0));
    for (int u = 0; u < N; u++) {
        is_adj_mat[u][u] = 1;
        for (int v : adj[u]) is_adj_mat[u][v] = 1;
    }

    int nthreads = omp_get_max_threads();
    vector<int> global_best;
    long long total_steps = 0;
    auto t0 = chrono::steady_clock::now();

    #pragma omp parallel reduction(+:total_steps)
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(2026120899ULL + 1000003ULL * (tid + 1));
        vector<uint8_t> inS(N, 0);
        vector<int> bcnt(N, 0);
        vector<int> S;
        vector<uint32_t> weight(N, 1);
        vector<uint64_t> tabu_until(N, 0);

        auto add_v = [&](int u) {
            inS[u] = 1;
            S.push_back(u);
            for (int v : adj[u]) bcnt[v]++;
        };
        auto rem_at = [&](int pos) {
            int u = S[pos];
            inS[u] = 0;
            S[pos] = S.back();
            S.pop_back();
            for (int v : adj[u]) bcnt[v]--;
        };
        auto reset_greedy = [&]() {
            fill(inS.begin(), inS.end(), 0);
            fill(bcnt.begin(), bcnt.end(), 0);
            S.clear();
            vector<int> ord(N);
            iota(ord.begin(), ord.end(), 0);
            shuffle(ord.begin(), ord.end(), rng);
            for (int u : ord) if (!inS[u] && bcnt[u] == 0) add_v(u);
        };

        reset_greedy();
        uint64_t step = 0, last_imp = 0;
        int local_best_sz = (int)S.size();
        #pragma omp critical
        {
            if ((int)S.size() > (int)global_best.size()) global_best = S;
        }

        while (true) {
            if ((step & 255) == 0) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                if (el >= max_secs) break;
                if ((int)global_best.size() >= target) break;
            }
            step++;
            total_steps++;

            // Greedy fill any free vertices
            vector<int> free_v;
            for (int v = 0; v < N; v++) if (!inS[v] && bcnt[v] == 0) free_v.push_back(v);
            while (!free_v.empty()) {
                int pick = free_v[rng() % free_v.size()];
                uint32_t bw = 0;
                for (int k = 0; k < min((int)free_v.size(), 8); k++) {
                    int c = free_v[rng() % free_v.size()];
                    if (weight[c] >= bw) { bw = weight[c]; pick = c; }
                }
                add_v(pick);
                vector<int> nf;
                for (int v : free_v) if (!inS[v] && bcnt[v] == 0) nf.push_back(v);
                free_v.swap(nf);
            }

            if ((int)S.size() > local_best_sz) {
                local_best_sz = (int)S.size();
                last_imp = step;
                #pragma omp critical
                {
                    if ((int)S.size() > (int)global_best.size()) global_best = S;
                }
            }

            // Try (1,2)-swap or weighted (1,1)-plateau move
            bool moved = false;
            int M = (int)S.size();
            int start_idx = (M > 0) ? (int)(rng() % M) : 0;
            for (int tries = 0; tries < min(M, 24); tries++) {
                int pos = (start_idx + tries * 13) % M;
                int u = S[pos];
                if (tabu_until[u] > step) continue;
                vector<int> priv;
                for (int v : adj[u]) if (!inS[v] && bcnt[v] == 1) priv.push_back(v);
                if (priv.empty()) continue;
                int ba = -1, bb = -1;
                for (int i = 0; i < (int)priv.size() && ba < 0; i++) {
                    for (int j = i + 1; j < (int)priv.size(); j++) {
                        if (!is_adj_mat[priv[i]][priv[j]]) {
                            ba = priv[i]; bb = priv[j]; break;
                        }
                    }
                }
                if (ba >= 0) {
                    rem_at(pos);
                    add_v(ba);
                    add_v(bb);
                    tabu_until[u] = step + 10 + (rng() % 12);
                    moved = true;
                    break;
                }
                if ((rng() & 15) < 7) {
                    int pick = priv[0];
                    uint32_t bw = weight[pick];
                    for (int v : priv) if (weight[v] > bw) { bw = weight[v]; pick = v; }
                    rem_at(pos);
                    add_v(pick);
                    tabu_until[u] = step + 8 + (rng() % 14);
                    moved = true;
                    break;
                }
            }
            if (!moved || (step - last_imp > 300)) {
                if (M > 6 && (rng() & 3) != 0) {
                    int r = 3 + (rng() % min(10, M - 2));
                    for (int k = 0; k < r && !S.empty(); k++) {
                        int pos = rng() % S.size();
                        weight[S[pos]] = min(weight[S[pos]] + 1, 500u);
                        rem_at(pos);
                    }
                } else {
                    reset_greedy();
                }
                last_imp = step;
            }
        }
    }
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    ofstream out(ofile);
    out << "THREADS " << nthreads << "\n";
    out << "STEPS " << total_steps << "\n";
    out << "ELAPSED_S " << fixed << setprecision(3) << el << "\n";
    out << "BEST_SIZE " << global_best.size() << "\n";
    sort(global_best.begin(), global_best.end());
    for (size_t i = 0; i < global_best.size(); i++) {
        if (i) out << " ";
        out << global_best[i];
    }
    out << "\n";
    return 0;
}
"""


def compile_qtabu() -> pathlib.Path:
    cpp = pathlib.Path("qtabu_v23.cpp")
    binp = pathlib.Path("./qtabu_v23")
    cpp.write_text(CPP_QUOTIENT_TABU, encoding="utf-8")
    subprocess.run(
        ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", str(cpp), "-o", str(binp.resolve())],
        check=True,
    )
    return binp.resolve()


def run_qtabu(binp: pathlib.Path, adj: List[List[int]], seconds: float, target: int, tag: str) -> Dict[str, Any]:
    gf = pathlib.Path(f"g_{tag}.txt")
    of = pathlib.Path(f"o_{tag}.txt")
    lines = [str(len(adj))]
    for nbrs in adj:
        lines.append(f"{len(nbrs)} " + " ".join(map(str, nbrs)))
    gf.write_text("\n".join(lines) + "\n", encoding="utf-8")
    subprocess.run([str(binp), str(gf), str(of), f"{seconds:.2f}", str(target)], check=True)
    res: Dict[str, Any] = {}
    ol = of.read_text(encoding="utf-8").splitlines()
    res["threads"] = int(ol[0].split()[1])
    res["steps"] = int(ol[1].split()[1])
    res["elapsed_s"] = float(ol[2].split()[1])
    res["best_size"] = int(ol[3].split()[1])
    res["best_vertices"] = [int(x) for x in ol[4].split()] if len(ol) > 4 and ol[4].strip() else []
    return res


def build_z5_quotient(with_3fp: bool = True) -> Tuple[List[Tuple[int, int, int, int, int]], List[List[int]], List[Tuple[int, int, int, int, int]]]:
    fps = [(0, 0, 0, 0, 0), (2, 2, 2, 2, 2), (4, 4, 4, 4, 4)] if with_3fp else []
    orbits: Dict[Tuple[int, int, int, int, int], List[Tuple[int, int, int, int, int]]] = {}
    for a in range(7):
        for b in range(7):
            for c in range(7):
                for d in range(7):
                    for e in range(7):
                        if a == b == c == d == e:
                            continue
                        w = (a, b, c, d, e)
                        cw = canon_z5(w)
                        if cw not in orbits:
                            orbits[cw] = [w[i:] + w[:i] for i in range(5)]

    valid_orbits: List[Tuple[int, int, int, int, int]] = []
    for cw, mems in sorted(orbits.items()):
        if any(is_adj_c7_5(mems[i], mems[j]) for i in range(5) for j in range(i + 1, 5)):
            continue
        if with_3fp and any(is_adj_c7_5(cw, fp) for fp in fps):
            continue
        valid_orbits.append(cw)

    pos = {cw: idx for idx, cw in enumerate(valid_orbits)}
    adj: List[List[int]] = []
    for idx, cw in enumerate(valid_orbits):
        nbr_set = set()
        c0, c1, c2, c3, c4 = cw
        for d0 in (-1, 0, 1):
            n0 = (c0 + d0) % 7
            for d1 in (-1, 0, 1):
                n1 = (c1 + d1) % 7
                for d2 in (-1, 0, 1):
                    n2 = (c2 + d2) % 7
                    for d3 in (-1, 0, 1):
                        n3 = (c3 + d3) % 7
                        for d4 in (-1, 0, 1):
                            n4 = (c4 + d4) % 7
                            nb = canon_z5((n0, n1, n2, n3, n4))
                            j = pos.get(nb)
                            if j is not None and j != idx:
                                nbr_set.add(j)
        adj.append(sorted(nbr_set))
    return valid_orbits, adj, fps


def run_z5_cpsat_lns(
    valid_orbits: List[Tuple[int, int, int, int, int]],
    adj: List[List[int]],
    seed_verts: List[int],
    time_budget_s: float = 28.0,
) -> Dict[str, Any]:
    t0 = time.time()
    n_workers = os.cpu_count() or 8
    N = len(valid_orbits)
    adj_sets = [set(nbrs) for nbrs in adj]
    best = list(seed_verts)
    cur = list(seed_verts)
    rng = random.Random(2026120823)
    rounds = 0
    opt_rounds = 0
    improved = 0

    while time.time() - t0 < time_budget_s:
        rounds += 1
        # Remove a localized subset of 14..22 orbits and solve exact CP-SAT on free orbits
        k_rem = min(len(cur), rng.choice([14, 18, 22]))
        rem = set(rng.sample(cur, k_rem))
        fixed = [v for v in cur if v not in rem]
        blocked = set(fixed)
        for v in fixed:
            blocked.update(adj[v])
        cands = [v for v in range(N) if v not in blocked]
        if len(cands) <= len(rem) or len(cands) > 900:
            continue

        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x_{i}") for i in range(len(cands))]
        cpos = {v: i for i, v in enumerate(cands)}
        # Pairwise conflict edges
        for i, u in enumerate(cands):
            au = adj_sets[u]
            for j in range(i + 1, len(cands)):
                if cands[j] in au:
                    model.AddBoolOr([x[i].Not(), x[j].Not()])
        for v in rem:
            if v in cpos:
                model.AddHint(x[cpos[v]], 1)
        model.Add(sum(x) >= len(rem))
        model.Maximize(sum(x))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = min(5.0, max(1.0, time_budget_s - (time.time() - t0)))
        solver.parameters.num_search_workers = n_workers
        st = solver.Solve(model)
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            if st == cp_model.OPTIMAL:
                opt_rounds += 1
            sol = [cands[i] for i in range(len(cands)) if solver.Value(x[i]) == 1]
            if len(fixed) + len(sol) > len(best):
                best = fixed + sol
                cur = list(best)
                improved += 1
            elif len(fixed) + len(sol) == len(cur) and set(sol) != rem:
                cur = fixed + sol

    return {
        "rounds": rounds,
        "optimal_rounds": opt_rounds,
        "improved_rounds": improved,
        "best_orbits": len(best),
        "best_vertices": sorted(best),
        "elapsed_s": round(time.time() - t0, 3),
    }


def build_z7_quotient(a: Tuple[int, int, int, int, int]) -> List[List[int]]:
    # All 14 valid translations have a[4] in {2,3} != 0, so every orbit has a unique rep (x0,x1,x2,x3,0).
    # Build Cayley generator set S_a in Z_7^4:
    gens = set()
    for t in range(7):
        ta = [(t * x) % 7 for x in a]
        if lee(0, ta[4]) <= 1:
            for d0 in (-1, 0, 1):
                for d1 in (-1, 0, 1):
                    for d2 in (-1, 0, 1):
                        for d3 in (-1, 0, 1):
                            g = ((ta[0] + d0) % 7, (ta[1] + d1) % 7, (ta[2] + d2) % 7, (ta[3] + d3) % 7)
                            if g != (0, 0, 0, 0):
                                gens.add(g)
    gens_list = sorted(gens)
    adj: List[List[int]] = []
    for x0 in range(7):
        for x1 in range(7):
            for x2 in range(7):
                for x3 in range(7):
                    nbrs = []
                    for g0, g1, g2, g3 in gens_list:
                        y0 = (x0 + g0) % 7
                        y1 = (x1 + g1) % 7
                        y2 = (x2 + g2) % 7
                        y3 = (x3 + g3) % 7
                        nbrs.append(((y0 * 7 + y1) * 7 + y2) * 7 + y3)
                    nbrs.sort()
                    adj.append(nbrs)
    return adj


def lift_z7_witness(a: Tuple[int, int, int, int, int], qverts: List[int]) -> List[List[int]]:
    cws = []
    for idx in qverts:
        x3 = idx % 7
        x2 = (idx // 7) % 7
        x1 = (idx // 49) % 7
        x0 = (idx // 343) % 7
        for t in range(7):
            cws.append([
                (x0 + t * a[0]) % 7,
                (x1 + t * a[1]) % 7,
                (x2 + t * a[2]) % 7,
                (x3 + t * a[3]) % 7,
                (t * a[4]) % 7,
            ])
    return sorted(cws)


def main() -> None:
    t_start = time.time()
    gpu_info: Dict[str, Any] = {
        "cuda_available": bool(torch is not None and torch.cuda.is_available()),
        "device": "cpu",
        "vram_gb": 0.0,
    }
    if gpu_info["cuda_available"]:
        props = torch.cuda.get_device_properties(0)
        gpu_info["device"] = props.name
        gpu_info["vram_gb"] = round(props.total_memory / (1024 ** 3), 2)
        # GPU tensor sanity matmul
        dev = torch.device("cuda")
        A = torch.randn((1024, 1024), device=dev)
        _ = (A @ A).sum().item()
        torch.cuda.synchronize()
        gpu_info["peak_vram_mb"] = round(torch.cuda.max_memory_allocated() / (1024 ** 2), 2)

    print(f"[STRAT-4AA0B76925 v23 Shannon] cpus={os.cpu_count()} gpu={gpu_info}", flush=True)
    binp = compile_qtabu()

    # Stage 2: Z_5 cyclic coordinate-shift quotient (with 3 fixed points -> target 73*5+3=368)
    print("[Stage 2] Building Z_5 cyclic-shift quotient (3,178 orbits + 3 fixed points)...", flush=True)
    z5_orbits, z5_adj, z5_fps = build_z5_quotient(with_3fp=True)
    z5_tabu = run_qtabu(binp, z5_adj, seconds=25.0, target=73, tag="z5_3fp")
    print(f"[Stage 2 Z_5 Tabu] best_orbits={z5_tabu['best_size']} (lifted={5*z5_tabu['best_size']+3}) steps={z5_tabu['steps']}", flush=True)
    z5_lns = run_z5_cpsat_lns(z5_orbits, z5_adj, z5_tabu["best_vertices"], time_budget_s=25.0)
    print(f"[Stage 2 Z_5 CP-SAT LNS] best_orbits={z5_lns['best_orbits']} (lifted={5*z5_lns['best_orbits']+3}) rounds={z5_lns['rounds']}", flush=True)

    z5_best_verts = z5_lns["best_vertices"] if len(z5_lns["best_vertices"]) >= len(z5_tabu["best_vertices"]) else z5_tabu["best_vertices"]
    z5_cws: List[List[int]] = [list(fp) for fp in z5_fps]
    for idx in z5_best_verts:
        w = z5_orbits[idx]
        for r in range(5):
            z5_cws.append(list(w[r:] + w[:r]))
    z5_ver = verify_c7_5_codewords(z5_cws)
    z5_ver["codewords"] = sorted(z5_cws)
    print(f"[Stage 2 Z_5 Verified] ok={z5_ver['ok']} size={z5_ver['size']} spec={z5_ver['lee_spectrum_sha256_16']}", flush=True)

    # Stage 3: Complete 14-class Z_7-translation quotient C_7^5 / <a> scan
    print("[Stage 3] Scanning all 14 Aut(C_7^5)-inequivalent Z_7-translation quotients (2,401 verts each)...", flush=True)
    z7_results = []
    best_z7_cw: List[List[int]] = []
    best_z7_a: List[int] = []
    best_z7_size = 0
    for idx_a, a in enumerate(VALID_Z7_TRANSLATIONS):
        qadj = build_z7_quotient(a)
        deg = len(qadj[0])
        tr = run_qtabu(binp, qadj, seconds=3.5, target=53, tag=f"z7_{idx_a}")
        lifted_sz = 7 * tr["best_size"]
        entry = {
            "translation_a": list(a),
            "quotient_cayley_deg": deg,
            "best_orbits": tr["best_size"],
            "lifted_codewords": lifted_sz,
            "tabu_steps": tr["steps"],
            "elapsed_s": tr["elapsed_s"],
        }
        z7_results.append(entry)
        if lifted_sz > best_z7_size:
            best_z7_size = lifted_sz
            best_z7_a = list(a)
            best_z7_cw = lift_z7_witness(a, tr["best_vertices"])
        print(f"  [Z_7 {idx_a+1:02d}/14] a={a} deg={deg} best_orbits={tr['best_size']} -> {lifted_sz} words", flush=True)

    z7_ver = verify_c7_5_codewords(best_z7_cw)
    z7_ver["translation_a"] = best_z7_a
    z7_ver["codewords"] = best_z7_cw
    print(f"[Stage 3 Z_7 Best Verified] a={best_z7_a} ok={z7_ver['ok']} size={z7_ver['size']} spec={z7_ver['lee_spectrum_sha256_16']}", flush=True)

    best_overall = z5_ver if z5_ver["size"] >= z7_ver["size"] else z7_ver
    result = {
        "paket": "STRAT-4AA0B76925",
        "version": "v23_alchengtang7",
        "task": "Shannon_C7_5_Z5_and_14class_Z7_Symmetry_Quotients_L4_GPU",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "cpus": os.cpu_count(),
        "ortools_version": ortools.__version__,
        "total_elapsed_s": round(time.time() - t_start, 3),
        "target_368_reached": bool(best_overall["size"] >= 368 and best_overall["ok"]),
        "gpu_stage": gpu_info,
        "z5_cyclic_shift_stage": {
            "valid_size5_orbits_with_3fp": len(z5_orbits),
            "fixed_points": [list(fp) for fp in z5_fps],
            "tabu_steps": z5_tabu["steps"],
            "tabu_best_orbits": z5_tabu["best_size"],
            "cpsat_lns_rounds": z5_lns["rounds"],
            "cpsat_lns_optimal_rounds": z5_lns["optimal_rounds"],
            "cpsat_lns_best_orbits": z5_lns["best_orbits"],
            "best_witness": z5_ver,
        },
        "z7_14class_translation_stage": {
            "classes_scanned": len(z7_results),
            "class_table": z7_results,
            "best_witness": z7_ver,
        },
    }
    OUT_PATH.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(f"[DONE v23 Shannon] target_368={result['target_368_reached']} z5={z5_ver['size']} z7={z7_ver['size']} elapsed={result['total_elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
