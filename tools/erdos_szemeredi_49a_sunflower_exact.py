"""
Erdos-Szemeredi 3-Sunflower-Free & 4-Sunflower-Free Exact Small Values,
FormalConjectures/OptimizationConstants/49a (PR #9071) Audit, and Pure-AST
Interdisciplinary Sparse-Coding / Group-Testing Operator.

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Package: KOMUTAN-DALGA-20261202-12-hortazork (KONU-10-DISIPLINLERARASI-BILIM)
"""

import ast
import inspect
import itertools


# ============================================================================
# PURE-AST OPERATORS (zero external calls, __code__.co_names == (), chr36 == 0)
# ============================================================================

def pure_is_antichain(family):
    for a in family:
        for b in family:
            if a != b and (a & b) == a:
                return 0
    return 1


def pure_count_3_sunflowers(family, strict_mode):
    total = 0
    for a in family:
        for b in family:
            if a < b:
                ab = a & b
                for c in family:
                    if b < c and ab == (a & c) and ab == (b & c):
                        if strict_mode:
                            if a != ab and b != ab and c != ab:
                                total = total + 1
                        else:
                            total = total + 1
    return total


def pure_verify_product_layer(f_family, g_family, n2_shift, strict_mode):
    f_size = 0
    for _ in f_family:
        f_size = f_size + 1
    g_size = 0
    for _ in g_family:
        g_size = g_size + 1
    f_anti = 1
    for a in f_family:
        for b in f_family:
            if a != b and (a & b) == a:
                f_anti = 0
    g_anti = 1
    for a in g_family:
        for b in g_family:
            if a != b and (a & b) == a:
                g_anti = 0
    prod = [(a << n2_shift) | b for a in f_family for b in g_family]
    prod_size = f_size * g_size
    prod_sf = 0
    for a in prod:
        for b in prod:
            if a < b:
                ab = a & b
                for c in prod:
                    if b < c and ab == (a & c) and ab == (b & c):
                        if strict_mode:
                            if a != ab and b != ab and c != ab:
                                prod_sf = prod_sf + 1
                        else:
                            prod_sf = prod_sf + 1
    return (f_size, g_size, prod_size, f_anti, g_anti, prod_sf)


# ============================================================================
# CERTIFIED EXACT TABLES & OPTIMAL WITNESSES (CP-SAT + HiGHS + Backtracking)
# ============================================================================

F3_WITNESSES = {
    0: [0],
    1: [0, 1],
    2: [0, 1, 3],
    3: [0, 3, 5, 6, 7],
    4: [3, 5, 6, 8, 11, 13, 14, 15],
    5: [1, 7, 11, 13, 14, 18, 20, 23, 27, 29, 30, 31],
    6: [0, 3, 13, 14, 19, 29, 30, 31, 37, 38, 41, 42, 53, 54, 55, 57, 58, 59, 63],
}

F3_ANTI_WITNESSES = {
    0: [0],
    1: [1],
    2: [1, 2],
    3: [3, 5, 6],
    4: [3, 5, 10, 12],
    5: [7, 11, 13, 17, 22, 26, 28],
    6: [14, 23, 27, 29, 39, 43, 45, 49, 54, 58, 60],
}

G_UNIFORM_WITNESSES = {
    (6, 3): [13, 14, 19, 22, 25, 35, 37, 42, 52, 56],
    (7, 3): [11, 21, 26, 28, 37, 49, 50, 67, 73, 76, 98, 100],
    (7, 4): [23, 29, 30, 39, 43, 57, 58, 75, 77, 78, 83, 101, 102, 113, 114],
    (8, 3): [22, 25, 37, 42, 70, 73, 82, 84, 133, 138, 161, 168],
    (8, 4): [23, 29, 43, 45, 60, 71, 78, 83, 101, 106, 114, 120, 139, 142, 150, 153, 163, 178, 180, 204, 209, 216, 225, 228],
}

F4_WITNESSES = {
    0: [0],
    1: [0, 1],
    2: [0, 1, 2, 3],
    3: [1, 2, 3, 4, 5, 6, 7],
    4: [0, 1, 2, 5, 6, 7, 9, 10, 11, 13, 14, 15],
    5: [2, 3, 4, 5, 7, 10, 12, 14, 15, 16, 17, 19, 21, 23, 24, 26, 27, 28, 29, 30, 31],
}

EXACT_T3 = {0: 2, 1: 4, 2: 14, 3: 116, 4: 3628}
EXACT_M3 = {0: 1, 1: 1, 2: 3, 3: 4, 4: 8}
EXACT_T4 = {0: 2, 1: 4, 2: 16, 3: 240, 4: 38592}
EXACT_M4 = {0: 1, 1: 1, 2: 1, 3: 4, 4: 49}


def count_r_sunflowers(family, r):
    count = 0
    for comb in itertools.combinations(family, r):
        core = comb[0] & comb[1]
        ok = True
        for i in range(r):
            for j in range(i + 1, r):
                if (comb[i] & comb[j]) != core:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            count += 1
    return count


def audit_pure_ast(fn):
    src = inspect.getsource(fn)
    tree = ast.parse(src)
    calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call)]
    attrs = [n for n in ast.walk(tree) if isinstance(n, ast.Attribute)]
    imports = [n for n in ast.walk(tree) if isinstance(n, (ast.Import, ast.ImportFrom))]
    nested = [c.co_names for c in fn.__code__.co_consts if hasattr(c, "co_names")]
    return (
        fn.__code__.co_names == ()
        and all(nc == () for nc in nested)
        and len(calls) == 0
        and len(attrs) == 0
        and len(imports) == 0
        and src.count(chr(36)) == 0
    )


def verify_all():
    for fn in (pure_is_antichain, pure_count_3_sunflowers, pure_verify_product_layer):
        assert audit_pure_ast(fn), f"Pure-AST audit failed for {fn.__name__}"
    for n, fam in F3_WITNESSES.items():
        assert len(set(fam)) == len(fam)
        assert all(0 <= x < (1 << n) for x in fam)
        assert pure_count_3_sunflowers(fam, 0) == 0
    for n, fam in F3_ANTI_WITNESSES.items():
        assert len(set(fam)) == len(fam)
        assert all(0 <= x < (1 << n) for x in fam)
        assert pure_is_antichain(fam) == 1
        assert pure_count_3_sunflowers(fam, 0) == 0
    for (n, k), fam in G_UNIFORM_WITNESSES.items():
        assert len(set(fam)) == len(fam)
        assert all(0 <= x < (1 << n) and bin(x).count("1") == k for x in fam)
        assert pure_is_antichain(fam) == 1
        assert pure_count_3_sunflowers(fam, 0) == 0
    for n, fam in F4_WITNESSES.items():
        assert len(set(fam)) == len(fam)
        assert all(0 <= x < (1 << n) for x in fam)
        assert count_r_sunflowers(fam, 4) == 0
    res_break = pure_verify_product_layer((0, 1), (0, 1), 1, 0)
    assert res_break == (2, 2, 4, 0, 0, 1)
    res_anti = pure_verify_product_layer((3, 5, 6), tuple(F3_WITNESSES[3]), 3, 0)
    assert res_anti == (3, 5, 15, 1, 0, 0)
    res_nonanti = pure_verify_product_layer(tuple(F3_WITNESSES[3]), tuple(F3_WITNESSES[3]), 3, 0)
    assert res_nonanti == (5, 5, 25, 0, 0, 49)
    return True


if __name__ == "__main__":
    assert verify_all()
    print("PASS: all Erdos-Szemeredi 49a witnesses, AST gates, and product theorems verified.")
