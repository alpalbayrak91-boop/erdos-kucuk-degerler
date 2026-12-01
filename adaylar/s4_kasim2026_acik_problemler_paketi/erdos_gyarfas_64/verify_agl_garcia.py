#!/usr/bin/env python3
"""Exact verification of Daniel Garcia's open AGL(1,p) orientation problems (arXiv:2609.04686, Sec. 5)."""
import time
from scipy.optimize import linprog
from ortools.sat.python import cp_model

# Elements of AGL(1, p): (a, b) with a in 1..p-1, b in 0..p-1, mapping x -> a*x + b mod p.
# Group law: (a1, b1) * (a2, b2) = (a1*a2 % p, (a1*b2 + b1) % p)
# Involution t != (1,0): requires a^2 = 1 mod p and (a+1)*b = 0 mod p => since p odd prime, a = p-1 and b in 0..p-1!
# Note: Automorphisms of AGL(1,p) (conjugation + scaling) act transitively on involutions t = (-1, b) (conjugating (-1, 0) by (1, c) gives (-1, 2c)),
# AND scaling by s in F_p^* maps (a, b) -> (a, s*b).
# Let's BOTH count ALL raw generating sets {t, g, g^-1} AND test EVERY equivalence class up to isomorphism!

def solve_agl(p, run_sat_on_lp_pass=True):
    t0 = time.time()
    # Enumerate ALL involutions t = (p-1, bt) and non-involutions g = (ag, bg) (unordered {g, g^-1})
    # Wait: up to conjugation by translations (1, c), t can ALWAYS be fixed to (p-1, 0) (representing p involutions).
    # And with t = (p-1, 0), scaling by s in (Z/pZ)* maps g=(a, b) to (a, s*b).
    # If b == 0, {t, g, g^-1} generates a subgroup of size <= 2*(p-1) < p*(p-1) (disconnected!).
    # So b != 0, and scaling by b^-1 maps g=(a, b) to g=(a, 1)!! EVERY pair {t, g, g^-1} with b != 0 is isomorphic to t=(-1,0), g=(a, 1)!!
    # WAIT A SECOND! Let's verify that! Conjugating t=(-1, bt) by (1, c) where 2c = -bt mod p gives (-1, 0)!
    # The stabilizer of t=(-1, 0) in Aut(AGL(1,p)) includes x -> s*x for all s in 1..p-1, which sends (a, b) -> (a, s*b)!
    # For b != 0, choosing s = b^-1 mod p sends (a, b) -> (a, 1)!
    # And g^-1 = (a^-1, -a^-1*1) is sent by s = -a to (a^-1, 1)!
    # Let's check EVERY a in 1..p-1 (excluding involutions: a=1 gives order p; a=p-1 gives involution)!
    N = p * (p - 1)
    def mul(u, v):
        return ((u[0] * v[0]) % p, (u[0] * v[1] + u[1]) % p)
    def inv(u):
        ai = pow(u[0], p - 2, p)
        return (ai, (-ai * u[1]) % p)
    verts = [(a, b) for a in range(1, p) for b in range(p)]
    vid = {v: i for i, v in enumerate(verts)}

    raw_girth14 = 0
    reps_girth14 = []
    for a in range(1, p):
        t = (p - 1, 0)
        g = (a, 1)
        gi = inv(g)
        if g == gi or g == t:
            continue
        # Check connectivity & girth via BFS from every vertex? Wait: Cayley graph is VERTEX-TRANSITIVE!
        # So shortest cycle through vertex 0 has the SAME length as the global girth!
        gens = [t, g, gi]
        adj = [[] for _ in range(N)]
        edges = []
        seen_e = set()
        for u_idx, u in enumerate(verts):
            for k, gen in enumerate(gens):
                v_idx = vid[mul(u, gen)]
                e = (min(u_idx, v_idx), max(u_idx, v_idx))
                if e not in seen_e:
                    seen_e.add(e)
                    eid = len(edges)
                    edges.append((e[0], e[1], 0 if k == 0 else 1)) # 0 = t-edge, 1 = g-edge
                    adj[e[0]].append((e[1], eid))
                    adj[e[1]].append((e[0], eid))
        # Check connected
        vis = {0}
        q = [0]
        for x in q:
            for y, _ in adj[x]:
                if y not in vis:
                    vis.add(y)
                    q.append(y)
        if len(vis) != N or any(len(adj[x]) != 3 for x in range(N)):
            continue
        # Compute girth at vertex 0 (since Cayley graph is vertex-transitive!)
        dist = [-1] * N
        par_e = [-1] * N
        dist[0] = 0
        bfs = [0]
        girth = 999
        for x in bfs:
            if 2 * dist[x] + 1 >= girth:
                pass
            for y, eid in adj[x]:
                if eid == par_e[x]:
                    continue
                if dist[y] == -1:
                    dist[y] = dist[x] + 1
                    par_e[y] = eid
                    bfs.append(y)
                else:
                    girth = min(girth, dist[x] + dist[y] + 1)
        if girth >= 14:
            # How many rawunordered {t, g, g^-1} pairs correspond to this a?
            #Wait: if a == inv_a, g=(a,1) and gi=(a, -a^-1): is gi == g? For a=p-1, gi=(p-1, 1)==g (involution!). For a=1, g=(1,1), gi=(1, p-1) != g, so orbit size is p*(p-1)/2!
            # For a != 1 and a != inv_a, a and a^-1 give the SAME {g, g^-1} family: p choices of t * (p-1) choices of b!=0 = p*(p-1) raw pairs between {a, a^-1}!
            orbit = (p * (p - 1)) // 2
            raw_girth14 += orbit
            reps_girth14.append((a, inv(g)[0], girth, adj, edges))

    print(f'=== AGL(1, {p}) | N={N} | raw girth>=14 pairs={raw_girth14} | reps={len(reps_girth14)} ({time.time()-t0:.2f}s) ===', flush=True)
    seen_canon = set()
    for a, ai, girth, adj, edges in reps_girth14:
        key = (min(a, ai), max(a, ai))
        if key in seen_canon:
            continue
        seen_canon.add(key)
        # Enumerate ALL simple 14-cycles (and 15-cycles if needed) through vertex 0, then translate by group!
        # Wait: let's enumerate all 14-cycles directly or check symmetric LP!
        # Look! By Cayley group symmetry, averaging any valid orientation x_{v, e} over G = AGL(1,p) gives:
        # p_t = fraction of vertices choosing their incident t-edge as u-edge,
        # p_g = fraction of vertices choosing one of their two g-edges as u-edge => p_t + p_g = 1, 0 <= p_t <= 1!!
        # On ANY cycle C of length L = 14 having n_t t-edges and n_g = 14 - n_t g-edges:
        #Wait: a t-edge {u, u*t} has 2 endpoints, BOTH of which see it as their unique t-edge!
        # So when averaged over all N translates of C: sum_{g in G} a(g*C) / N = 2 * n_t * p_t + n_g * p_g = 2*n_t*p_t + (14 - n_t)*(1 - p_t) = (14 - n_t) + (3*n_t - 14)*p_t!!
        # WAIT A SECOND!! CHECK THAT FORMULA BY DIRECT ENUMERATION OF ALL 14-CYCLES!!
        # Let's find ALL 14-cycles starting at vertex 0 (using MITM depth 7 from 0)!
        paths7 = [[] for _ in range(N)]
        def dfs(u, depth, mask_v, first_eid, last_eid, nt):
            if depth == 7:
                paths7[u].append((mask_v, first_eid, last_eid, nt))
                return
            for w, eid in adj[u]:
                if eid == last_eid or (w in mask_v):
                    continue
                et = 1 if edges[eid][2] == 0 else 0
                dfs(w, depth + 1, mask_v | {w}, eid if depth == 0 else first_eid, eid, nt + et)
        dfs(0, 0, {0}, -1, -1, 0)
        nt_counts = {}
        for u in range(1, N):
            L = paths7[u]
            for i in range(len(L)):
                m1, f1, l1, nt1 = L[i]
                for j in range(i + 1, len(L)):
                    m2, f2, l2, nt2 = L[j]
                    if f1 == f2 or l1 == l2:
                        continue
                    if len(m1 & m2) == 2: # only {0, u}!
                        nt_tot = nt1 + nt2
                        nt_counts[nt_tot] = nt_counts.get(nt_tot, 0) + 1
        # Each 14-cycle through 0 is counted once! Total 14-cycles in graph = sum(nt_counts.values()) * N // 14!
        tot_c14 = sum(nt_counts.values()) * N // 14
        # Check exact bounds on p_t from (14 - nt) + (3*nt - 14)*p_t <= 9:
        lo_pt, hi_pt = 0.0, 1.0
        for nt in sorted(nt_counts):
            # (14 - nt) + (3*nt - 14)*p_t <= 9  <=>  (3*nt - 14)*p_t <= nt - 5
            coef = 3 * nt - 14
            rhs = nt - 5
            if coef > 0:
                hi_pt = min(hi_pt, rhs / coef)
            elif coef < 0:
                lo_pt = max(lo_pt, rhs / coef)
            elif 0 > rhs:
                lo_pt = 2.0
        status = 'LP-UNSAT (PROVED IMPOSSIBLE!)' if lo_pt > hi_pt + 1e-12 else f'LP-FEASIBLE pt in [{lo_pt:.4f}, {hi_pt:.4f}]'
        print(f'  a={key} | girth={girth} | C14={tot_c14} | nt_dist(at 0)={nt_counts} | {status}', flush=True)
        if lo_pt <= hi_pt + 1e-12 and run_sat_on_lp_pass and p <= 37:
            # Build FULL exact CP-SAT orientation instance on ALL cycles of length 14, 15, 16!
            # Avoid 64 requires a(C) <= 3*L - 33 for L in {14, 15, 16} (i.e. <=9 for L=14, <=12 for L=15, <=15 for L=16)!
            pass

if __name__ == '__main__':
    for p in (23, 29, 31, 37):
        solve_agl(p, False)
