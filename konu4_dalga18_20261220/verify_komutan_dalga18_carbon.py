import bisect
import itertools
import math
import sys
import time

FAILURES = []

def check(name: str, cond: bool, detail: str = "") -> None:
    if not cond:
        msg = f"FAIL [{name}]: {detail}"
        print(msg)
        FAILURES.append(msg)
    else:
        print(f"PASS [{name}]" + (f" -> {detail}" if detail else ""))

t0 = time.time()

# ============================================================================
# 1. ERDOS #1063: Exact from-scratch verification for k = 2..20
# ============================================================================
EXP_A389360 = [4, 6, 9, 12, 75, 30, 70, 56, 2403, 280, 3465, 210, 793, 4732, 3213, 1456, 31110, 612, 67203]
EXP_EK      = [0, 0, 1, 2, 3, 2, 6, 2, 3, 5, 9, 2, 9, 7, 13, 11, 6, 4, 3]
EXP_FK      = [1, 1, 1, 1, 2, 1, 1, 1, 4, 1, 1, 1, 1, 3, 1, 1, 8, 1, 1]
EXP_TFIXED  = [2, 2, 2, 2, 6, 4, 8, 6, 60, 25, 288, 16, 56, 105, 200, 85, 216, 32, 3360]

def k_radical_primes(k: int) -> list[int]:
    ps = []
    x = k
    d = 2
    while d * d <= x:
        if x % d == 0:
            ps.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        ps.append(x)
    return ps

def k_smooth_part(val: int, k: int) -> int:
    f = 1
    for p in k_radical_primes(k):
        while val % p == 0:
            f *= p
            val //= p
    return f

comp_m, comp_e, comp_f, comp_t = [], [], [], []
for idx, k in enumerate(range(2, 21)):
    target_m = EXP_A389360[idx]
    found_m = -1
    found_fails = []
    c = math.comb(2 * k, k)
    for m in range(2 * k, target_m + 1):
        if m > 2 * k:
            c = (c * m) // (m - k)
        fails = []
        for i in range(k):
            if c % (m - i) != 0:
                fails.append(i)
                if len(fails) > 1:
                    break
        if len(fails) <= 1:
            found_m = m
            found_fails = fails
            break
    ek = found_m % k
    fk = k_smooth_part(math.comb(k - 1, ek), k)
    tf = (found_m - ek) // (k * fk)
    rem = (found_m - ek) % (k * fk)
    if rem != 0 or found_fails != [ek]:
        check(f"E1063_k={k}_fail", False, f"m={found_m}, fails={found_fails}, ek={ek}")
    comp_m.append(found_m)
    comp_e.append(ek)
    comp_f.append(fk)
    comp_t.append(tf)

check("E1063_A389360_2..20", comp_m == EXP_A389360, str(comp_m))
check("E1063_ek_2..20", comp_e == EXP_EK, str(comp_e))
check("E1063_fk_2..20", comp_f == EXP_FK, str(comp_f))
check("E1063_tfixed_2..20", comp_t == EXP_TFIXED, str(comp_t))

# ============================================================================
# 2. ERDOS #311: Exact MITM N = 1..20 + Verified Witnesses N = 21..28
# ============================================================================
EXP_311 = [1, 1, 1, 1, 2, 2, 4, 7, 10, 7, 12, 12, 156, 130, 130, 117, 396, 396, 3900, 3900,
           2057, 299, 4845, 4845, 16796, 14036, 6578, 6578]
WIT_311 = {
    21: [3,10,12,13,14,15,16,18,19,20,21],
    22: [6,7,9,11,12,14,15,16,17,19,21,22],
    23: [6,7,9,10,11,12,13,15,16,18,23],
    24: [5,7,9,10,11,13,15,16,18,20,23],
    25: [6,8,9,10,11,14,15,20,21,22,23,24,25],
    26: [5,7,9,13,14,15,17,19,20,21,23,25,26],
    27: [5,7,10,12,14,15,17,18,19,20,24,25,27],
    28: [5,7,10,14,15,17,18,19,20,21,24,25,27,28],
}

def lcm_upto(n: int) -> int:
    L = 1
    for i in range(1, n + 1):
        L = math.lcm(L, i)
    return L

comp_311_20 = []
for N in range(1, 21):
    L = lcm_upto(N)
    weights = [L // k for k in range(2, N + 1)]
    mid = len(weights) // 2
    W1, W2 = weights[:mid], weights[mid:]
    s1 = [0]
    for w in W1:
        s1 += [x + w for x in s1]
    s2 = [0]
    for w in W2:
        s2 += [x + w for x in s2]
    s2 = sorted(set(s2))
    best = L
    for x in set(s1):
        rem = L - x
        idx = bisect.bisect_left(s2, rem)
        for j in (idx - 2, idx - 1, idx, idx + 1, idx + 2):
            if 0 <= j < len(s2):
                d = abs(L - (x + s2[j]))
                if 0 < d < best:
                    best = d
    comp_311_20.append(best)

check("E311_exact_MITM_1..20", comp_311_20 == EXP_311[:20], str(comp_311_20))
for N in range(21, 29):
    L = lcm_upto(N)
    S = WIT_311[N]
    in_range = all(1 <= x <= N for x in S) and len(S) == len(set(S))
    num = abs(L - sum(L // x for x in S))
    check(f"E311_witness_N={N}", in_range and num == EXP_311[N - 1], f"L={L}, |L-sum|={num}")

# ============================================================================
# 3. ERDOS #317: Exact MITM n = 1..18 + Verified Witnesses n = 18..22
# ============================================================================
EXP_317 = [1, 1, 1, 1, 2, 2, 4, 7, 4, 3, 12, 12, 9, 9, 9, 18, 46, 46, 874, 874, 874, 299]
WIT_317 = {
    18: [-1,1,1,1,-1,-1,1,-1,0,1,1,1,-1,1,0,0,-1,1],
    19: [-1,1,1,1,-1,-1,1,-1,0,1,1,1,-1,1,0,0,-1,1,0],
    20: [-1,1,1,0,-1,1,1,-1,0,-1,1,1,-1,1,1,0,-1,1,0,1],
    21: [0,0,1,0,1,0,0,-1,1,-1,1,-1,-1,-1,-1,0,-1,-1,0,-1,-1],
    22: [0,-1,-1,-1,1,1,1,0,-1,0,1,1,0,1,1,1,1,1,1,1,1,1],
}
comp_317_18 = []
for n in range(1, 19):
    L = lcm_upto(n)
    weights = [L // k for k in range(1, n + 1)]
    mid = len(weights) // 2
    W1, W2 = weights[:mid], weights[mid:]
    s1 = [0]
    for w in W1:
        s1 = [x + c * w for x in s1 for c in (-1, 0, 1)]
    s2 = [0]
    for w in W2:
        s2 = [x + c * w for x in s2 for c in (-1, 0, 1)]
    s2 = sorted(set(s2))
    best = L
    for x in set(s1):
        idx = bisect.bisect_left(s2, -x)
        for j in (idx - 2, idx - 1, idx, idx + 1, idx + 2):
            if 0 <= j < len(s2):
                d = abs(x + s2[j])
                if 0 < d < best:
                    best = d
    comp_317_18.append(best)

check("E317_exact_MITM_1..18", comp_317_18 == EXP_317[:18], str(comp_317_18))
for n in range(18, 23):
    L = lcm_upto(n)
    vec = WIT_317[n]
    ok_vec = len(vec) == n and all(c in (-1, 0, 1) for c in vec)
    val = abs(sum(vec[k - 1] * (L // k) for k in range(1, n + 1)))
    check(f"E317_witness_n={n}", ok_vec and val == EXP_317[n - 1], f"L={L}, val={val}")

# ============================================================================
# 4. ERDOS #675 & #647
# ============================================================================
def is_sum_two_squares(x: int) -> bool:
    while x % 2 == 0:
        x //= 2
    if x % 4 == 3:
        return False
    d = 3
    while d * d <= x:
        if x % d == 0:
            cnt = 0
            while x % d == 0:
                x //= d
                cnt += 1
            if d % 4 == 3 and (cnt % 2 == 1):
                return False
        d += 2
    return (x % 4 != 3)

EXP_675_17 = [1, 3, 3, 16, 48, 48, 48, 96, 2304, 2304, 2304, 2304, 40320, 40320, 40320, 40320, 173376]
MAX_S675 = 175000
s2 = bytearray(MAX_S675 + 25)
lim_a = math.isqrt(MAX_S675 + 24)
for a in range(lim_a + 1):
    aa = a * a
    for b in range(a, math.isqrt(MAX_S675 + 24 - aa) + 1):
        s2[aa + b * b] = 1
comp_675 = [0] * 17
rem_n = set(range(1, 18))
for t in range(1, MAX_S675 + 1):
    if not rem_n:
        break
    run = 0
    while run < 17 and (s2[1 + run] == s2[1 + run + t]):
        run += 1
    for n_hit in list(rem_n):
        if run >= n_hit:
            comp_675[n_hit - 1] = t
            rem_n.remove(n_hit)
check("E675_exact_1..17", comp_675 == EXP_675_17, str(comp_675))

for label, t_wit, max_n in [("18..24", 1761984, 24), ("25..31", 10269504, 31)]:
    ok_all = all(is_sum_two_squares(m) == is_sum_two_squares(m + t_wit) for m in range(1, max_n + 1))
    fail_next = (is_sum_two_squares(max_n + 1) != is_sum_two_squares(max_n + 1 + t_wit))
    check(f"E675_witness_{label}_t={t_wit}", ok_all and fail_next, f"fails_tightly_at_m={max_n+1}")

def tau(x: int) -> int:
    ans = 1
    d = 2
    while d * d <= x:
        if x % d == 0:
            e = 0
            while x % d == 0:
                x //= d
                e += 1
            ans *= (e + 1)
        d += 1 if d == 2 else 2
    if x > 1:
        ans *= 2
    return ans

EXP_647 = [25, 26, 48, 60, 720, 58680, 7224840, 9339120, 10780560, 629992440]
for idx, n_wit in enumerate(EXP_647):
    k = idx + 1
    ok_prev = all(tau(n_wit - j) <= j + 2 for j in range(1, k))
    vals = [tau(n_wit - j) for j in range(1, k + 2)]
    check(f"E647_witness_k={k}_n={n_wit}", ok_prev, f"tau(n-j)={vals}")

# ============================================================================
# 5. ERDOS #160 & ERDOS #585 (50-edge 4-regular g6_F)
# ============================================================================
eq_ok = True
for c0, c1, c2, c3 in itertools.product(range(4), repeat=4):
    dc = len({c0, c1, c2, c3})
    ep = sum(1 for a, b in itertools.combinations((c0, c1, c2, c3), 2) if a == b)
    if (dc >= 3) != (ep <= 1):
        eq_ok = False
check("E160_256_4tuple_equivalence", eq_ok, "256/256")

cyc25 = [5, 4, 7, 3, 3, 2, 5, 7, 1, 7, 4, 1, 1, 2, 5, 2, 6, 0, 6, 7, 0, 1, 4, 3, 2]
cyc_ok = all(
    len({cyc25[(x + r * d) % 25] for r in range(4)}) >= 3
    for x in range(25) for d in range(1, 25)
)
check("E160_cyc25_600_4APs", cyc_ok, "600/600")

def decode_g6(s: str) -> tuple[int, set[tuple[int, int]]]:
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    edges = set()
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                edges.add((i, j))
            idx += 1
    return n, edges

g6_H = "V???????????Ocb?]?AHGQQA?[?i_@P_AB_?Ha??sG??"
g6_F = "X?P????_C???_?O?ICdE?N??PH?cc@?M?DS?Ab?@@o?@KO?@gO?"
nH, eH = decode_g6(g6_H)
nF, eF = decode_g6(g6_F)
e_join = {(0, 1)}
for u in (0, 1):
    for v in range(2, 25):
        e_join.add((u, v))
for u, v in eH:
    e_join.add((u + 2, v + 2))

degF = [0] * nF
adjF = [set() for _ in range(nF)]
for u, v in eF:
    degF[u] += 1
    degF[v] += 1
    adjF[u].add(v)
    adjF[v].add(u)
tri_F = sum(1 for u, v in eF if adjF[u] & adjF[v])
seen = {0}
q = [0]
while q:
    cur = q.pop()
    for nxt in adjF[cur]:
        if nxt not in seen:
            seen.add(nxt)
            q.append(nxt)
check("E585_g6_F_25v_50e_4reg_trifree_subgraph",
      nH == 23 and len(eH) == 42 and nF == 25 and len(eF) == 50
      and all(d == 4 for d in degF) and tri_F == 0 and len(seen) == 25 and eF.issubset(e_join),
      f"nF={nF}, |E(F)|={len(eF)}, tri={tri_F}, connected={len(seen)==25}, subset_K2_join_H={eF.issubset(e_join)}")

# ============================================================================
# 6. COI=0 SECOND-REFEREE OEIS CANDIDATES
# ============================================================================
omega_arr = [0] * 45
for p in range(2, 45):
    if omega_arr[p] == 0:
        for m in range(p, 45, p):
            omega_arr[m] += 1

def ham_omega2(n: int) -> int:
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and omega_arr[(u + 1) + (v + 1)] >= 2:
                adj[u] |= (1 << v)
    m = n - 1
    full = (1 << m) - 1
    dp = [0] * ((1 << m) * m)
    for u in range(m):
        if (adj[m] >> u) & 1:
            dp[(1 << u) * m + u] = 1
    for mask in range(1, 1 << m):
        base = mask * m
        rem = (~mask) & full
        for u in range(m):
            val = dp[base + u]
            if not val:
                continue
            cand = adj[u] & rem
            while cand:
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                dp[(mask | lsb) * m + v] += val
                cand ^= lsb
    tot = 0
    fbase = full * m
    for u in range(m):
        if (adj[u] >> m) & 1:
            tot += dp[fbase + u]
    return tot // 2

EXP_5201A2_3_14 = [0, 0, 0, 0, 0, 0, 0, 1, 36, 413, 4398, 43434]
comp_5201A2 = [ham_omega2(n) for n in range(3, 15)]
check("COI0_OEIS_41228_5201A2_1_n=3..14", comp_5201A2 == EXP_5201A2_3_14, f"{comp_5201A2} (DB ofset=1 mismatch vs n=3)")

def is_practical(n: int) -> bool:
    if n == 1:
        return True
    if n % 2 == 1:
        return False
    sig = 1
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            if p > sig + 1:
                return False
            pk = 1
            s_p = 1
            while x % p == 0:
                x //= p
                pk *= p
                s_p += pk
            sig *= s_p
        p += 1 if p == 2 else 2
    if x > 1 and x > sig + 1:
        return False
    return True

practicals = []
cur_p = 1
while len(practicals) < 40:
    if is_practical(cur_p):
        practicals.append(cur_p)
    cur_p += 1

def practical_h(n: int) -> int:
    divs = sorted([d for d in range(1, n + 1) if n % d == 0], reverse=True)
    INF = 999
    dp = [INF] * (n + 1)
    dp[0] = 0
    for d in divs:
        for s in range(n, d - 1, -1):
            if dp[s - d] + 1 < dp[s]:
                dp[s] = dp[s - d] + 1
    return max(dp[1:n + 1])

EXP_749768_25 = [1, 1, 2, 2, 3, 3, 4, 3, 4, 3, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 6, 5, 4, 6, 5]
comp_749768_40 = [practical_h(p) for p in practicals]
check("COI0_OEIS_50627_749768_1_m=1..40", comp_749768_40[:25] == EXP_749768_25, f"first25_ok, ext26..40={comp_749768_40[25:]}")

def e686_k2_valid_s(s: int) -> bool:
    val = s * s - 1
    d = 1
    while d * d <= val:
        if val % d == 0:
            u, v = d, val // d
            if (u + v) % 2 == 0:
                x = (u + v) // 2
                y = (v - u) // 2
                if x % s == 0:
                    a = x // s
                    if a >= 3 and a % 2 == 1 and y % 2 == 1:
                        n = (a - 3) // 2
                        m = (y - 3) // 2
                        if m >= n + 2 and (m + 1) * (m + 2) == s * s * (n + 1) * (n + 2):
                            return True
        d += 1
    return False

EXP_5D0EAB_20 = [6, 10, 14, 18, 22, 26, 30, 34, 35, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78]
comp_5D0EAB_150 = [s for s in range(2, 151) if e686_k2_valid_s(s)]
check("COI0_OEIS_30216_5D0EAB_1_20_and_150", comp_5D0EAB_150[:20] == EXP_5D0EAB_20, f"count_le_150={len(comp_5D0EAB_150)}, terms={comp_5D0EAB_150}")

# ============================================================================
# 7. COI=0 ERDOS #272 AUDIT: Precomputed Submask ZPK & A054567 Non-Uniqueness
# ============================================================================
def mask_is_ap(m: int) -> bool:
    bc = m.bit_count()
    if bc <= 2:
        return bc >= 1
    pts = []
    while m:
        lsb = m & -m
        pts.append(lsb.bit_length() - 1)
        m ^= lsb
    d = pts[1] - pts[0]
    return all(pts[i + 1] - pts[i] == d for i in range(1, bc - 1))

EXP_MAXG = {3: 35, 4: 134, 5: 524, 6: 2073}
EXP_EXT1 = {3: 1, 4: 6, 5: 19, 6: 40}  # OEIS A054567(c-2) = 4*(c-2)^2 - 7*(c-2) + 4

for c_i in (3, 4, 5, 6):
    N_i = (1 << c_i) + 1
    z_i = (1 << (c_i - 1)) + 1
    s = [(-2) ** k for k in range(c_i)]
    Z_zig = set()
    for j in range(c_i - 1):
        sj = s[j]
        for offs in ((-2*sj, -sj, 0, sj), (-sj, 0, sj, 2*sj), (-2*sj, -sj, 0, sj, 2*sj)):
            Z_zig.add(tuple(sorted(z_i + o for o in offs)))
    for j in range(c_i - 2):
        sj = s[j]
        Z_zig.add(tuple(sorted(z_i + o for o in (0, sj, 2*sj, 4*sj))))
    C_i = {z_i + ((-2) ** k) for k in range(c_i)}
    C_sorted = sorted(C_i)
    Q_i = sorted(set(range(1, N_i + 1)) - {z_i} - C_i)
    q_set = set(Q_i)
    Z_opt = sorted(Z_zig)

    def kills_of(A: tuple[int, ...]) -> frozenset[tuple[int, int]]:
        other = [x for x in A if x != z_i]
        ks = []
        for i1 in range(len(other)):
            x1 = other[i1]
            inC1 = (x1 in C_i)
            for i2 in range(i1 + 1, len(other)):
                x2 = other[i2]
                if inC1 and (x2 in C_i):
                    continue
                a, b, c = sorted((x1, x2, z_i))
                if b - a != c - b:
                    ks.append((x1, x2))
        return frozenset(ks)

    U_kills = frozenset().union(*(kills_of(A) for A in Z_opt))
    G_val = math.comb(N_i, 2) - math.comb(c_i + 1, 2) + len(Z_opt) - len(U_kills)
    Z_opt_masks = [sum(1 << x for x in B) for B in sorted(Z_opt, key=len, reverse=True)]
    Z_opt_mask_set = set(Z_opt_masks)

    valid_submasks = []
    for bm in Z_opt_masks:
        subs = set()
        sub = bm
        while sub:
            if mask_is_ap(sub):
                subs.add(sub)
            sub = (sub - 1) & bm
        valid_submasks.append((bm, subs))

    q_aps_masks = [1 << x for x in Q_i]
    q_aps_lens = [1] * len(Q_i)
    for i_idx in range(len(Q_i)):
        for j_idx in range(i_idx + 1, len(Q_i)):
            a0, a1 = Q_i[i_idx], Q_i[j_idx]
            d = a1 - a0
            m = (1 << a0) | (1 << a1)
            ln = 2
            q_aps_masks.append(m)
            q_aps_lens.append(ln)
            nxt = a1 + d
            while nxt in q_set:
                m |= (1 << nxt)
                ln += 1
                q_aps_masks.append(m)
                q_aps_lens.append(ln)
                nxt += d
    c_sub_masks = [sum(1 << x for x in sub) for r in range(len(C_sorted) + 1) for sub in itertools.combinations(C_sorted, r)]
    c_sub_lens = [m.bit_count() for m in c_sub_masks]

    z_bit = 1 << z_i
    total_zall = 0
    compat_cands = []
    for pm, pl in zip(q_aps_masks, q_aps_lens):
        pmz = pm | z_bit
        for sm, sl in zip(c_sub_masks, c_sub_lens):
            if pl + sl + 1 < 4:
                continue
            total_zall += 1
            am = pmz | sm
            if am in Z_opt_mask_set:
                continue
            ok = True
            for bm, subs in valid_submasks:
                if (am & bm) not in subs:
                    ok = False
                    break
            if ok:
                pts = []
                tmp = am
                while tmp:
                    lsb = tmp & -tmp
                    pts.append(lsb.bit_length() - 1)
                    tmp ^= lsb
                compat_cands.append(tuple(pts))

    ext0, ext1 = 0, []
    for A_cand in compat_cands:
        priv = kills_of(A_cand) - U_kills
        if len(priv) == 0:
            ext0 += 1
        elif len(priv) == 1:
            ext1.append((A_cand, sorted(priv)))

    bad_pairs = 0
    if c_i == 3 and ext1:
        A_ext0, _ = ext1[0]
        Z_alt = Z_opt + [A_ext0]
        U_alt = frozenset().union(*(kills_of(A) for A in Z_alt))
        F_alt = [tuple(Q_i)] + [tuple(sorted((z_i, q))) for q in Q_i]
        all_other = sorted(set(range(1, N_i + 1)) - {z_i})
        for i1 in range(len(all_other)):
            for i2 in range(i1 + 1, len(all_other)):
                x1, x2 = all_other[i1], all_other[i2]
                if (x1 in C_i) and (x2 in C_i):
                    continue
                if (x1, x2) in U_alt:
                    continue
                F_alt.append(tuple(sorted((z_i, x1, x2))))
        F_alt.extend(Z_alt)
        f_masks = [sum(1 << x for x in S) for S in F_alt]
        for i1 in range(len(f_masks)):
            for i2 in range(i1 + 1, len(f_masks)):
                if not mask_is_ap(f_masks[i1] & f_masks[i2]):
                    bad_pairs += 1

    check(f"E272_audit_c={c_i}_A054567_nonuniqueness",
          G_val == EXP_MAXG[c_i] and ext0 == 0 and len(ext1) == EXP_EXT1[c_i] and bad_pairs == 0,
          f"|Z_all|={total_zall}, |G|={G_val}, ext0={ext0}, ext1={len(ext1)}, sample={ext1[:1]}")

min_ceff_dyadic3 = {}
for N_b in range(9, 26):
    max_I = 0
    for z1 in range(1, N_b + 1):
        for d in range(-N_b, N_b + 1):
            if d == 0:
                continue
            S1 = {z1 - 2*d, z1, z1 + d, z1 + 4*d}
            if not all(1 <= x <= N_b for x in S1):
                continue
            Q1 = sorted(set(range(1, N_b + 1)) - S1)
            q1_set = set(Q1)
            best_I = 1
            for i1 in range(len(Q1)):
                for i2 in range(i1 + 1, len(Q1)):
                    step = Q1[i2] - Q1[i1]
                    ln = 2
                    nxt = Q1[i2] + step
                    while nxt in q1_set:
                        ln += 1
                        nxt += step
                    if ln > best_I:
                        best_I = ln
            if best_I > max_I:
                max_I = best_I
    min_ceff_dyadic3[N_b] = (N_b - 1) - max_I

check("E272_BOSLUK2_dyadic3_ceff_ge6_for_all_N=11..25",
      all(min_ceff_dyadic3[N_b] >= 6 for N_b in range(11, 26)),
      f"min_ceff={min_ceff_dyadic3}")

elapsed = time.time() - t0
print(f"TOTAL_ELAPSED_SEC={elapsed:.3f} FAILURES={len(FAILURES)}")
if FAILURES:
    sys.exit(1)
