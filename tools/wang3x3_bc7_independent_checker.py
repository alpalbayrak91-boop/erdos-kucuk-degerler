# SPDX-License-Identifier: MIT
"""
Standalone, zero-dependency Python BC7 proof-tree verifier, exact branch-and-bound
coset-profile enumerator, and Class 399 GL_3(F_2) monotonicity checker for Wang 3x3
F2 symmetry classes 240, 241, and 399 (STRAT-A9474C7424).

Directly implements the semantics of tejasvi/rank333-f2 lean/BranchCheck7.lean
(BC7.checkS) and BranchCheck6.lean from first principles over F_2^{3x3}:
  - Computes 3x3 matrix multiplication tensor slices T(X) for all X in 1..511.
  - Computes GL_3(F_2) (order 168), right-action orbit minima ORBM (15 orbits),
    and stabilizer orbit minima CORB[b] from scratch.
  - Parses every bit of a BC7 hex certificate, checks every OVER leaf via exact F_2
    Gaussian elimination (rank(T(X) + sum b_i c_i^T) > unassigned_count(X)),
    checks every tight record (ucnt <= rank) and slack-1 record (ucnt <= rank + 1),
    and verifies exhaustive coverage of every surviving (b, c) candidate pair.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

E_240 = [10, 19, 68, 161, 261]
DUAL_240 = [299, 160, 111, 26]

E_241 = [10, 19, 68, 162, 258]
DUAL_241 = [299, 160, 68, 17]

E_399 = [10, 20, 96, 164]
DUAL_399 = [256, 148, 116, 10, 1]

CLASS_BASES: Dict[str, List[int]] = {
    "240": E_240,
    "241": E_241,
    "399": E_399,
}

PAR = [bin(i).count("1") & 1 for i in range(512)]


def mat_mul_f2(a: int, b: int) -> int:
    res = 0
    for i in range(3):
        ra = (a >> (3 * i)) & 7
        for j in range(3):
            s = 0
            for k in range(3):
                if ((ra >> k) & 1) and ((b >> (3 * k + j)) & 1):
                    s ^= 1
            if s:
                res |= 1 << (3 * i + j)
    return res


def mat_det_f2(a: int) -> int:
    m = [[(a >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
    return (
        (m[0][0] & ((m[1][1] & m[2][2]) ^ (m[1][2] & m[2][1])))
        ^ (m[0][1] & ((m[1][0] & m[2][2]) ^ (m[1][2] & m[2][0])))
        ^ (m[0][2] & ((m[1][0] & m[2][1]) ^ (m[1][1] & m[2][0])))
    )


def build_gl3() -> Tuple[List[int], Dict[int, int]]:
    gl3 = [x for x in range(1, 512) if mat_det_f2(x) == 1]
    inv: Dict[int, int] = {}
    for g in gl3:
        for h in gl3:
            if mat_mul_f2(g, h) == 273:
                inv[g] = h
                break
    return gl3, inv


def span_f2(basis: Sequence[int]) -> Set[int]:
    s = {0}
    for v in basis:
        s = s | {x ^ v for x in s}
    return s


def verify_duality(primal: Sequence[int], dual: Sequence[int]) -> bool:
    p_span = span_f2(primal)
    d_ker = {x for x in range(512) if all(PAR[x & d] == 0 for d in dual)}
    return p_span == d_ker and len(p_span) == (1 << len(primal))


def domain_from_E(E_basis: Sequence[int]) -> Set[int]:
    return {X for X in range(1, 512) if all(PAR[X & e] == 0 for e in E_basis)}


def verify_class399_monotonicity(
    gl3: Sequence[int] | None = None, gl3_inv: Dict[int, int] | None = None
) -> Dict[str, object]:
    if gl3 is None or gl3_inv is None:
        gl3, gl3_inv = build_gl3()
    P = 0x15C
    Q = 0x197
    P_inv = gl3_inv[P]
    Q_inv = gl3_inv[Q]
    K399 = sorted(span_f2(E_399))
    K241 = span_f2(E_241)
    images = [mat_mul_f2(mat_mul_f2(P, v), Q) for v in K399]
    all_in = all(img in K241 for img in images)
    inj = len(set(images)) == 16
    return {
        "P_hex": hex(P),
        "P_inv_hex": hex(P_inv),
        "Q_hex": hex(Q),
        "Q_inv_hex": hex(Q_inv),
        "P_det": mat_det_f2(P),
        "Q_det": mat_det_f2(Q),
        "P_mul_P_inv": mat_mul_f2(P, P_inv),
        "Q_mul_Q_inv": mat_mul_f2(Q, Q_inv),
        "all_16_points_in_K241": all_in,
        "injective": inj,
        "valid": bool(
            all_in
            and inj
            and mat_mul_f2(P, P_inv) == 273
            and mat_mul_f2(Q, Q_inv) == 273
        ),
    }


def enumerate_pure_python_bnb(
    constraints: Sequence[Tuple[int, int, int, Sequence[int]]], r_target: int = 17
) -> List[Tuple[int, ...]]:
    """Pure-Python exact branch-and-bound enumerator for 15-coset capacity IPs."""
    point_caps = [r_target] * 15
    caps = [c[2] for c in constraints]
    var_to_c: List[List[int]] = [[] for _ in range(15)]
    for ci, (_, _, cap_s, c_idx) in enumerate(constraints):
        if len(c_idx) == 1:
            point_caps[c_idx[0]] = min(point_caps[c_idx[0]], cap_s)
        for v in c_idx:
            var_to_c[v].append(ci)

    suf_max = [0] * 16
    for i in range(14, -1, -1):
        suf_max[i] = suf_max[i + 1] + point_caps[i]

    sols: List[Tuple[int, ...]] = []
    cur = [0] * 15
    rem_cap = list(caps)

    def dfs(pos: int, rem: int) -> None:
        if rem == 0:
            sols.append(tuple(cur))
            return
        if pos == 15 or rem > suf_max[pos]:
            return
        ub = min(rem, point_caps[pos])
        for ci in var_to_c[pos]:
            if rem_cap[ci] < ub:
                ub = rem_cap[ci]
                if ub == 0:
                    break
        lb = max(0, rem - suf_max[pos + 1])
        if lb > ub:
            return
        c_list = var_to_c[pos]
        for val in range(lb, ub + 1):
            cur[pos] = val
            if val:
                for ci in c_list:
                    rem_cap[ci] -= val
            dfs(pos + 1, rem - val)
            if val:
                for ci in c_list:
                    rem_cap[ci] += val
        cur[pos] = 0

    dfs(0, r_target)
    return sols


class BC7IndependentVerifier:
    """From-scratch bit-level BC7 proof-tree checker matching BranchCheck7.lean."""

    def __init__(self) -> None:
        Tt = [[[0] * 9 for _ in range(9)] for _ in range(9)]
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    Tt[3 * i + j][3 * j + k][3 * k + i] = 1
        self.TX: List[Tuple[int, ...]] = [(0,) * 9]
        for X in range(1, 512):
            rows = []
            for y in range(9):
                r = 0
                for z in range(9):
                    v = 0
                    for x in range(9):
                        if (X >> x) & 1:
                            v ^= Tt[x][y][z]
                    if v:
                        r |= 1 << z
                rows.append(r)
            self.TX.append(tuple(rows))

        gl3, gl3_inv = build_gl3()
        self.ORBM = 0
        self.CORB = [(1 << 512) - 2] * 512
        for b in range(1, 512):
            orb = {mat_mul_f2(b, S) for S in gl3}
            if b == min(orb):
                self.ORBM |= 1 << b
                stab = [S for S in gl3 if mat_mul_f2(b, S) == b]
                cmask = 0
                for c in range(1, 512):
                    c_orb = {mat_mul_f2(gl3_inv[S], c) for S in stab}
                    if c == min(c_orb):
                        cmask |= 1 << c
                self.CORB[b] = cmask

        full512 = (1 << 512) - 1
        self.NPERP = [0] * 512
        self.PERP = [0] * 512
        for v in range(512):
            m = 0
            for w in range(512):
                if PAR[v & w]:
                    m |= 1 << w
            self.NPERP[v] = m
            self.PERP[v] = full512 ^ m
        self.ALLNZ = full512 ^ 1

        self.ROOT_CACHE: Dict[int, Tuple[int, int, int, Tuple[int, ...], Tuple[int, ...]]] = {
            X: self._analyze_matrix(self.TX[X]) for X in range(1, 512)
        }

    @staticmethod
    def _analyze_matrix(
        rows: Sequence[int],
    ) -> Tuple[int, int, int, Tuple[int, ...], Tuple[int, ...]]:
        piv_col: Dict[int, Tuple[int, int]] = {}
        for z in range(9):
            col = 0
            for y in range(9):
                if (rows[y] >> z) & 1:
                    col |= 1 << y
            x = col
            p_vec = 1 << z
            for p in sorted(piv_col.keys(), reverse=True):
                if (x >> p) & 1:
                    bx, bp = piv_col[p]
                    x ^= bx
                    p_vec ^= bp
            if x:
                p = x.bit_length() - 1
                for q in list(piv_col.keys()):
                    qx, qp = piv_col[q]
                    if (qx >> p) & 1:
                        piv_col[q] = (qx ^ x, qp ^ p_vec)
                piv_col[p] = (x, p_vec)

        rk = len(piv_col)
        lm = 1
        for bx, _ in piv_col.values():
            new_lm = lm
            m = lm
            while m:
                lsb = m & -m
                new_lm |= 1 << ((lsb.bit_length() - 1) ^ bx)
                m ^= lsb
            lm = new_lm

        x_basis = [0] * 9
        for p, (_, bp) in piv_col.items():
            x_basis[p] = bp

        piv_row: Dict[int, Tuple[int, int]] = {}
        for y in range(9):
            x = rows[y]
            p_vec = 1 << y
            for p in sorted(piv_row.keys(), reverse=True):
                if (x >> p) & 1:
                    bx, bp = piv_row[p]
                    x ^= bx
                    p_vec ^= bp
            if x:
                p = x.bit_length() - 1
                for q in list(piv_row.keys()):
                    qx, qp = piv_row[q]
                    if (qx >> p) & 1:
                        piv_row[q] = (qx ^ x, qp ^ p_vec)
                piv_row[p] = (x, p_vec)

        rm = 1
        for bx, _ in piv_row.values():
            new_rm = rm
            m = rm
            while m:
                lsb = m & -m
                new_rm |= 1 << ((lsb.bit_length() - 1) ^ bx)
                m ^= lsb
            rm = new_rm

        g_basis = [0] * 9
        for p, (_, bp) in piv_row.items():
            g_basis[p] = bp

        return rk, lm, rm, tuple(x_basis), tuple(g_basis)

    @staticmethod
    def _eval_linear(basis: Tuple[int, ...], vec: int) -> int:
        res = 0
        v = vec
        while v:
            lsb = v & -v
            res ^= basis[lsb.bit_length() - 1]
            v ^= lsb
        return res

    def _analyze_residual(
        self, X: int, asg: Sequence[Tuple[int, int, int]]
    ) -> Tuple[int, int, int, Tuple[int, ...], Tuple[int, ...]]:
        if not any(PAR[a & X] for a, _, _ in asg):
            return self.ROOT_CACHE[X]
        rows = list(self.TX[X])
        for a, b, c in asg:
            if PAR[a & X]:
                bv = b
                while bv:
                    lsb = bv & -bv
                    rows[lsb.bit_length() - 1] ^= c
                    bv ^= lsb
        return self._analyze_matrix(rows)

    def verify_cert(
        self, terms: Sequence[int], dom_set: Set[int], hex_cert: str, expected_nbits: int
    ) -> Tuple[bool, str, int, int]:
        val = int(hex_cert, 16)
        n = len(terms)
        hxm = [0] * 512
        for X in dom_set:
            m = 0
            for t, a in enumerate(terms):
                if PAR[a & X]:
                    m |= 1 << t
            hxm[X] = m

        pos = 0
        nodes = 0

        def rd(k: int) -> int:
            nonlocal pos
            out = (val >> pos) & ((1 << k) - 1)
            pos += k
            return out

        def check_node(
            act: int,
            asg: List[Tuple[int, int, int]],
            recs: List[Tuple[int, int, int, Tuple[int, ...], Tuple[int, ...]]],
        ) -> Tuple[bool, str]:
            nonlocal nodes
            nodes += 1
            if rd(1) == 0:
                X = rd(9)
                if X not in dom_set:
                    return False, f"OVER X={X} not in domain"
                ucnt = (hxm[X] & act).bit_count()
                rk, _, _, _, _ = self._analyze_residual(X, asg)
                if not (rk > ucnt):
                    return False, f"OVER X={X} failed: rank={rk} <= ucnt={ucnt}"
                return True, "ok"

            t = rd(5)
            sym = rd(1) == 1
            cdir = rd(1) == 1
            n_nt = rd(4)
            nt_list = [rd(9) for _ in range(n_nt)]
            n_sl = rd(3)
            sl_list = [rd(9) for _ in range(n_sl)]

            if t >= n or not ((act >> t) & 1):
                return False, f"branch t={t} not active"
            if sym and len(asg) != 0:
                return False, f"sym=1 at non-root depth {len(asg)}"

            a = terms[t]
            new_recs = []
            for X in nt_list:
                if X not in dom_set:
                    return False, f"NT X={X} not in domain"
                ucnt = (hxm[X] & act).bit_count()
                rk, lm, rm, xb, gb = self._analyze_residual(X, asg)
                if not (ucnt <= rk):
                    return False, f"NT X={X} not tight: ucnt={ucnt} > rk={rk}"
                new_recs.append((X, lm, rm, xb, gb))

            all_recs = recs + new_recs
            part = [r for r in all_recs if PAR[r[0] & a]]

            sl_recs = []
            for X in sl_list:
                if X not in dom_set:
                    return False, f"SL X={X} not in domain"
                if not PAR[X & a]:
                    return False, f"SL X={X} does not pass through a={a}"
                ucnt = (hxm[X] & act).bit_count()
                rk, lm, rm, _, _ = self._analyze_residual(X, asg)
                if not (ucnt <= rk + 1):
                    return False, f"SL X={X} not slack-1: ucnt={ucnt} > rk+1={rk+1}"
                sl_recs.append((lm, rm))

            B = self.ALLNZ & (self.ORBM if sym else ((1 << 512) - 1))
            Cb = self.ALLNZ
            for _, lm, rm, _, _ in part:
                B &= lm
                Cb &= rm

            cands: List[Tuple[int, int]] = []
            if cdir:
                if Cb and B:
                    m_c = Cb
                    while m_c:
                        lsb_c = m_c & -m_c
                        c = lsb_c.bit_length() - 1
                        m_c ^= lsb_c
                        bm = B
                        for _, _, _, _, gb in part:
                            bm &= self.NPERP[self._eval_linear(gb, c)]
                            if not bm:
                                break
                        if bm:
                            for s_lm, s_rm in sl_recs:
                                if not ((s_rm >> c) & 1):
                                    bm &= s_lm
                                    if not bm:
                                        break
                        while bm:
                            lsb_b = bm & -bm
                            cands.append((lsb_b.bit_length() - 1, c))
                            bm ^= lsb_b
            else:
                if B:
                    m_b = B
                    while m_b:
                        lsb_b = m_b & -m_b
                        b = lsb_b.bit_length() - 1
                        m_b ^= lsb_b
                        cm = (Cb & self.CORB[b]) if sym else Cb
                        for _, _, _, xb, _ in part:
                            cm &= self.NPERP[self._eval_linear(xb, b)]
                            if not cm:
                                break
                        if cm:
                            for s_lm, s_rm in sl_recs:
                                if not ((s_lm >> b) & 1):
                                    cm &= s_rm
                                    if not cm:
                                        break
                        while cm:
                            lsb_c = cm & -cm
                            cands.append((b, lsb_c.bit_length() - 1))
                            cm ^= lsb_c

            act_next = act ^ (1 << t)
            for b, c in cands:
                upd_recs = []
                for X, lm, rm, xb, gb in all_recs:
                    if PAR[X & a]:
                        upd_recs.append(
                            (
                                X,
                                lm & self.PERP[self._eval_linear(gb, c)],
                                rm & self.PERP[self._eval_linear(xb, b)],
                                xb,
                                gb,
                            )
                        )
                    else:
                        upd_recs.append((X, lm, rm, xb, gb))
                ok, msg = check_node(act_next, [(a, b, c)] + asg, upd_recs)
                if not ok:
                    return False, msg
            return True, "ok"

        ok, msg = check_node((1 << n) - 1, [], [])
        if not ok:
            return False, msg, pos, nodes
        if pos != expected_nbits:
            return False, f"bit length mismatch: consumed={pos}, expected={expected_nbits}", pos, nodes
        if (val >> pos) != 0:
            return False, f"trailing nonzero bits past pos={pos}", pos, nodes
        return True, "ok", pos, nodes


def verify_dual_run_manifest(manifest_path: Path) -> Dict[str, object]:
    data = json.loads(manifest_path.read_text())
    verifier = BC7IndependentVerifier()
    sample_results = {}
    for cid in ("240", "241"):
        dom = domain_from_E(CLASS_BASES[cid])
        res_list = []
        for s in data["verified_bc7_certificate_samples"][cid]:
            ok, msg, bits, nodes = verifier.verify_cert(
                s["profile"], dom, s["hex_cert"], s["nbits"]
            )
            bad_hex = hex(int(s["hex_cert"], 16) ^ 1)[2:]
            neg_ok, _, _, _ = verifier.verify_cert(s["profile"], dom, bad_hex, s["nbits"])
            res_list.append(
                {
                    "label": s["label"],
                    "ok": ok,
                    "bits_match": bits == s["nbits"],
                    "nodes_match": nodes == s["nodes"],
                    "bitflip_rejected": not neg_ok,
                    "msg": msg,
                }
            )
        sample_results[cid] = res_list

    mono = verify_class399_monotonicity()
    all_ok = (
        verify_duality(E_240, DUAL_240)
        and verify_duality(E_241, DUAL_241)
        and verify_duality(E_399, DUAL_399)
        and bool(mono["valid"])
        and all(
            r["ok"] and r["bits_match"] and r["nodes_match"] and r["bitflip_rejected"]
            for cid in ("240", "241")
            for r in sample_results[cid]
        )
    )
    return {
        "all_verified": all_ok,
        "orbm_count": verifier.ORBM.bit_count(),
        "sample_results": sample_results,
        "class399_monotonicity": mono,
    }


if __name__ == "__main__":
    default_manifest = (
        Path(__file__).resolve().parent.parent
        / "data"
        / "wang3x3_classes_240_241_399_bc7_verified_dual_run.json"
    )
    print(json.dumps(verify_dual_run_manifest(default_manifest), indent=2))
