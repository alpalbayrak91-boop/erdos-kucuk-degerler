"""Independent finite-group subgroup lattice verifier for formal-conjectures PR #9299.

Constructs S_3 and C_3 x C_3 from scratch, enumerates all subgroups and normality,
and verifies that L(C_3 x C_3) ~= M_4 ~= L(S_3) yields 24 order isomorphisms with
0 preserving normality, and 18/24 automorphisms of L(S_3) breaking normality.
"""
from __future__ import annotations
import itertools
import json


def build_s3():
    elems = list(itertools.permutations((0, 1, 2)))

    def mul(p, q):
        return tuple(p[q[i]] for i in range(3))

    def inv(p):
        out = [0, 0, 0]
        for i, v in enumerate(p):
            out[v] = i
        return tuple(out)

    return elems, mul, inv


def build_c3xc3():
    elems = [(a, b) for a in range(3) for b in range(3)]

    def mul(p, q):
        return ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3)

    def inv(p):
        return ((-p[0]) % 3, (-p[1]) % 3)

    return elems, mul, inv


def all_subgroups(elems, mul, inv):
    subs = set()
    n = len(elems)
    for r in range(1, n + 1):
        if n % r != 0:
            continue
        for comb in itertools.combinations(elems, r):
            s = frozenset(comb)
            ok = True
            for a in s:
                if inv(a) not in s:
                    ok = False
                    break
                for b in s:
                    if mul(a, b) not in s:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                subs.add(s)
    return sorted(subs, key=lambda x: (len(x), sorted(x)))


def is_normal(subgroup, elems, mul, inv) -> bool:
    for g in elems:
        gi = inv(g)
        for h in subgroup:
            if mul(mul(g, h), gi) not in subgroup:
                return False
    return True


def analyze_m4_obstruction() -> dict[str, int]:
    s3_elems, s3_mul, s3_inv = build_s3()
    c3_elems, c3_mul, c3_inv = build_c3xc3()
    s3_subs = all_subgroups(s3_elems, s3_mul, s3_inv)
    c3_subs = all_subgroups(c3_elems, c3_mul, c3_inv)
    s3_norm = [is_normal(H, s3_elems, s3_mul, s3_inv) for H in s3_subs]
    c3_norm = [is_normal(H, c3_elems, c3_mul, c3_inv) for H in c3_subs]
    s3_poset = {(i, j) for i, a in enumerate(s3_subs) for j, b in enumerate(s3_subs) if a.issubset(b)}
    c3_poset = {(i, j) for i, a in enumerate(c3_subs) for j, b in enumerate(c3_subs) if a.issubset(b)}
    k = len(s3_subs)
    isos = [
        perm
        for perm in itertools.permutations(range(k))
        if all(((perm[i], perm[j]) in s3_poset) == ((i, j) in c3_poset) for i in range(k) for j in range(k))
    ]
    autos = [
        perm
        for perm in itertools.permutations(range(k))
        if all(((perm[i], perm[j]) in s3_poset) == ((i, j) in s3_poset) for i in range(k) for j in range(k))
    ]
    return {
        "S3_subgroups": len(s3_subs),
        "S3_normal_count": sum(s3_norm),
        "S3_nonnormal_count": len(s3_norm) - sum(s3_norm),
        "C3xC3_subgroups": len(c3_subs),
        "C3xC3_normal_count": sum(c3_norm),
        "poset_pairs_S3": len(s3_poset),
        "poset_pairs_C3xC3": len(c3_poset),
        "order_isos_C3xC3_to_S3": len(isos),
        "isos_preserving_normality": sum(
            1 for p in isos if all(s3_norm[p[i]] == c3_norm[i] for i in range(k))
        ),
        "S3_autos_total": len(autos),
        "S3_autos_breaking_normality": sum(
            1 for p in autos if any(s3_norm[p[i]] != s3_norm[i] for i in range(k))
        ),
    }


def main() -> int:
    print(json.dumps(analyze_m4_obstruction(), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
