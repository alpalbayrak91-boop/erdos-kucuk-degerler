#!/usr/bin/env python3
"""Exact 2-neighbor bootstrap burning b_2(C_n(1,3)) verifier + Saf-RUP LRAT certifier."""
import hashlib
import itertools
import json
import os
import subprocess
import sys
import time


def build_circulant_c13(n):
    if n < 7:
        raise ValueError(f"4-regular triangle-free C_n(1,3) requires n >= 7, got {n}")
    adj = [set() for _ in range(n)]
    for i in range(n):
        for d in (1, 3):
            adj[i].add((i + d) % n)
            adj[i].add((i - d) % n)
    return [sorted(s) for s in adj]


def simulate_b2(adj, seeds):
    n = len(adj)
    burned = set()
    history = []
    for s in seeds:
        nxt = set(burned)
        for v in range(n):
            if v not in burned:
                if sum(1 for w in adj[v] if w in burned) >= 2:
                    nxt.add(v)
        if s is not None:
            if not (0 <= s < n):
                raise ValueError(f"Seed out of range: {s}")
            nxt.add(s)
        burned = nxt
        history.append(len(burned))
    return len(burned) == n, history


def n_max_formula(T):
    if T < 4:
        raise ValueError("T >= 4 required")
    return (T * T + 3 * T - 4) // 2 - (1 if T % 2 == 0 else 0)


def conjectured_b2(n):
    T = 4
    while n_max_formula(T) < n:
        T += 1
    return T


def construct_c13_wave_seeds(T):
    """Explicit closed-form seeding schedule burning N(T) = (T^2+3T-4)/2 - [2|T] vertices in T rounds."""
    N = n_max_formula(T)
    m = T // 2
    pos = 0
    seeds = []
    for j in range(m - 1):
        L = 2 * T - 4 * j - 3
        r = (L - 1) // 2
        c = pos + r
        seeds.extend([(c - 1) % N, (c + 1) % N])
        pos += L + (4 if j < m - 2 else 0)
    if T % 2 == 1:
        seeds.extend([(pos + 4) % N, (pos + 6) % N, (pos + 8) % N])
    else:
        seeds.extend([(pos + 4) % N, (pos + 2) % N])
    return N, seeds


def write_b2_cnf(adj, T, path):
    V = len(adj)
    def b_var(t, v): return (t - 1) * V + v + 1
    def s_var(t, v): return T * V + (t - 1) * V + v + 1
    clauses = []
    nxt_var = 2 * T * V + 1
    for t in range(1, T + 1):
        svs = [s_var(t, v) for v in range(V)]
        r = [nxt_var + i for i in range(V - 1)]
        nxt_var += V - 1
        clauses.append([-svs[0], r[0]])
        for i in range(1, V - 1):
            clauses.append([-svs[i], r[i]])
            clauses.append([-r[i - 1], r[i]])
            clauses.append([-svs[i], -r[i - 1]])
        clauses.append([-svs[V - 1], -r[V - 2]])
    # Vertex-transitivity of C_n(1,3): without loss of generality s(1, 0) = True
    clauses.append([s_var(1, 0)])
    for v in range(V):
        clauses.append([-b_var(1, v), s_var(1, v)])
        clauses.append([-s_var(1, v), b_var(1, v)])
    for t in range(2, T + 1):
        for v in range(V):
            btv, bpv, stv = b_var(t, v), b_var(t - 1, v), s_var(t, v)
            clauses.append([-bpv, btv])
            clauses.append([-stv, btv])
            nbrs = adj[v]
            for u, w in itertools.combinations(nbrs, 2):
                clauses.append([-b_var(t - 1, u), -b_var(t - 1, w), btv])
            for u in nbrs:
                clauses.append([-btv, bpv, stv] + [b_var(t - 1, w) for w in nbrs if w != u])
    for v in range(V):
        clauses.append([b_var(T, v)])
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"p cnf {nxt_var - 1} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")
    return nxt_var - 1, len(clauses)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_wave_family(t_max=30):
    records = []
    for T in range(4, t_max + 1):
        N, seeds = construct_c13_wave_seeds(T)
        adj = build_circulant_c13(N)
        ok, hist = simulate_b2(adj, seeds)
        assert ok and len(seeds) == T and hist[-1] == N, f"Wave failed at T={T}, N={N}"
        # Verify 4-regularity and triangle-freeness
        assert all(len(nbrs) == 4 for nbrs in adj)
        for u in range(N):
            nu = set(adj[u])
            for v in adj[u]:
                assert nu.isdisjoint(adj[v]), f"Triangle in C_{N}(1,3)"
        records.append({"T": T, "N": N, "burned": hist[-1], "seeds": seeds if T <= 10 else seeds[:4] + ["..."]})
    return records


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "--selftest"
    if mode == "--selftest":
        recs = verify_wave_family(30)
        print(json.dumps({"status": "OK", "wave_verified_T": "4..30", "count": len(recs), "max_N": recs[-1]["N"]}))
        return
    if mode == "--certify":
        n_lo = int(sys.argv[2])
        n_hi = int(sys.argv[3])
        cert_dir = "/home/alp/dunyalab/data/certs_b2_c13_20261208"
        os.makedirs(cert_dir, exist_ok=True)
        out_json = "/home/alp/dunyalab/data/b2_circulant_c13_exact_20261208.json"
        data = json.load(open(out_json)) if os.path.exists(out_json) else {"records": {}}
        for n in range(n_lo, n_hi + 1):
            adj = build_circulant_c13(n)
            T_exact = conjectured_b2(n)
            T_lb = T_exact - 1
            # 1. Witness at T_exact
            cnf_sat = f"{cert_dir}/c{n}_13_t{T_exact}_sat.cnf"
            write_b2_cnf(adj, T_exact, cnf_sat)
            ps = subprocess.run(["kissat", "-q", cnf_sat], capture_output=True, text=True, check=False)
            assert ps.returncode == 10, f"Expected SAT for n={n}, T={T_exact}, got {ps.returncode}"
            vals = {int(x) for l in ps.stdout.splitlines() if l.startswith("v ") for x in l.split()[1:] if int(x) > 0}
            seeds = [next((v for v in range(n) if T_exact * n + (t - 1) * n + v + 1 in vals), None) for t in range(1, T_exact + 1)]
            ok, hist = simulate_b2(adj, seeds)
            assert ok, f"Witness simulation failed for n={n}"
            os.unlink(cnf_sat)
            # 2. UNSAT Saf-RUP LRAT at T_lb
            base = f"{cert_dir}/c{n}_13_t{T_lb}"
            cnf, drat, lrat = base + ".cnf", base + ".drat", base + ".lrat"
            nv, nc = write_b2_cnf(adj, T_lb, cnf)
            t0 = time.time()
            p1 = subprocess.run(["cadical", "-q", "--no-binary", cnf, drat], capture_output=True, text=True, check=False)
            assert p1.returncode == 20, f"Expected UNSAT for n={n}, T={T_lb}, got {p1.returncode}"
            p2 = subprocess.run(["drat-trim", cnf, drat, "-L", lrat], capture_output=True, text=True, check=False)
            assert p2.returncode == 0, f"drat-trim failed for n={n}, T={T_lb}"
            p3 = subprocess.run(["/tmp/fast_lrat_check2", cnf, lrat], capture_output=True, text=True, check=False)
            assert p3.returncode == 0 and "VERIFIED_CPP" in p3.stdout and "rat_steps=0" in p3.stdout, f"lrat_check failed: {p3.stdout}"
            os.unlink(drat)
            dt = round(time.time() - t0, 3)
            chk = p3.stdout.strip()
            rec = {
                "n": n,
                "b2_exact": T_exact,
                "witness_seeds": seeds,
                "witness_history": hist,
                "unsat_T": T_lb,
                "cnf_vars": nv,
                "cnf_clauses": nc,
                "cnf_sha256": sha256_file(cnf),
                "lrat_sha256": sha256_file(lrat),
                "lrat_check": chk,
                "elapsed_s": dt,
            }
            data["records"][str(n)] = rec
            print(f"n={n:2d} b2={T_exact} | {chk} ({dt}s)", flush=True)
        with open(out_json, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2, sort_keys=True)


if __name__ == "__main__":
    main()
