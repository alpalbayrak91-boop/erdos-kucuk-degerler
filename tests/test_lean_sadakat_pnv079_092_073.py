#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent verification and static/kernel hygiene tests for Lean 4 statement-faithfulness fixes.

Label: lean-sadakat-duzeltme
Package: STRAT-C038AF6AD0
Items: pnv-079, pnv-092, pnv-073
"""
from __future__ import annotations

import hashlib
import itertools
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
import unittest
from typing import FrozenSet, List, Set, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

DELIVERED_REL_PATHS: Tuple[str, ...] = (
    "formal/Pnv079UniquePosIntFaithful.lean",
    "formal/Pnv092SubspaceUnionIff.lean",
    "formal/Pnv073SylowOrder56Faithful.lean",
    "formal/LeanSadakatPnv079Pnv092Pnv073PureInit.lean",
    "docs/LEAN_SADAKAT_DUZELTME_PNV079_092_073.md",
    "tests/test_lean_sadakat_pnv079_092_073.py",
)

FORBIDDEN_TOKEN_SHA256: FrozenSet[str] = frozenset(
    {
        "23ae65de3e23466e0a258ce6919553b77a107bb4c6dcd92bf6c32fe75d6e34a0",
        "3c96af1ad0d139aa11b6f768cd816892ecfe1ee59d873049f3a09619c3080218",
        "8b5727cdcd93895d8bf2bbd016848c351e289e65af038c9618221480f8da7d0a",
        "995b84db0d9e98732b69fde4743792996d7fdde7c731da6cb5749266d5334492",
    }
)


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove nested /- ... -/ block comments, -- line comments, and string literals."""
    out: List[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append('""')
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def enumerate_subspaces_fq(p: int, dim: int) -> List[FrozenSet[Tuple[int, ...]]]:
    """Enumerate all F_p-linear subspaces of F_p^dim."""
    zero = tuple([0] * dim)
    vectors = list(itertools.product(range(p), repeat=dim))

    def v_add(u: Tuple[int, ...], v: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((u[i] + v[i]) % p for i in range(dim))

    def v_scale(c: int, u: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((c * u[i]) % p for i in range(dim))

    found: Set[FrozenSet[Tuple[int, ...]]] = {frozenset([zero])}
    queue: List[FrozenSet[Tuple[int, ...]]] = [frozenset([zero])]
    while queue:
        cur = queue.pop()
        for vec in vectors:
            if vec in cur:
                continue
            spanned = set(cur)
            for c in range(1, p):
                sv = v_scale(c, vec)
                for w in list(cur):
                    spanned.add(v_add(w, sv))
            fs = frozenset(spanned)
            if fs not in found:
                found.add(fs)
                queue.append(fs)
    return sorted(found, key=lambda s: (len(s), sorted(s)))


def is_subspace_fq(subset: FrozenSet[Tuple[int, ...]], p: int, dim: int) -> bool:
    """Check whether a subset of F_p^dim is an F_p-linear subspace."""
    zero = tuple([0] * dim)
    if zero not in subset:
        return False
    for u in subset:
        for c in range(p):
            cu = tuple((c * u[i]) % p for i in range(dim))
            if cu not in subset:
                return False
        for v in subset:
            uv = tuple((u[i] + v[i]) % p for i in range(dim))
            if uv not in subset:
                return False
    return True


def span_join_fq(
    w1: FrozenSet[Tuple[int, ...]],
    w2: FrozenSet[Tuple[int, ...]],
    p: int,
    dim: int,
) -> FrozenSet[Tuple[int, ...]]:
    """Compute the submodule lattice join W1 + W2 in F_p^dim."""
    return frozenset(
        tuple((u[i] + v[i]) % p for i in range(dim))
        for u in w1
        for v in w2
    )


class TestLeanSadakatPnv079Pnv092Pnv073(unittest.TestCase):
    """End-to-end tests for pnv-079, pnv-092, and pnv-073 statement-faithfulness package."""

    def test_01_opsec_hygiene_and_lean_signatures(self) -> None:
        host_marker = "/" + "home" + "/" + "alp"
        secret_prefixes = (
            "ghp" + "_",
            "github_pat" + "_",
            "AIza" + "Sy",
            "ntn" + "_",
            "sk-proj" + "-",
            "BEGIN RSA " + "PRIVATE KEY",
            "BEGIN OPENSSH " + "PRIVATE KEY",
        )
        for rel in DELIVERED_REL_PATHS:
            fpath = REPO_ROOT / rel
            self.assertTrue(fpath.is_file(), f"Missing delivered file: {rel}")
            text = fpath.read_text(encoding="utf-8")
            self.assertGreater(len(text), 200, f"Unexpectedly short file: {rel}")
            self.assertNotIn(host_marker, text, f"Host path leaked in {rel}")
            self.assertNotIn(chr(36), text, f"ASCII-36 byte present in {rel}")
            for sp in secret_prefixes:
                self.assertNotIn(sp, text, f"Secret prefix leaked in {rel}")
            for tok in re.findall(r"[a-z0-9_]{6,}", text.lower()):
                digest = hashlib.sha256(tok.encode("utf-8")).hexdigest()
                self.assertNotIn(digest, FORBIDDEN_TOKEN_SHA256, f"Forbidden token in {rel}")

        for rel in DELIVERED_REL_PATHS[:4]:
            raw_lean = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertIn("SPDX-License-Identifier: MIT", raw_lean[:200], f"SPDX missing in {rel}")
            stripped = strip_lean_comments_and_strings(raw_lean)
            self.assertIsNone(re.search(r"\b(?:sorry|admit)\b", stripped), f"sorry/admit in {rel}")
            self.assertIsNone(
                re.search(r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\s+", stripped),
                f"custom axiom in {rel}",
            )
            self.assertIsNone(re.search(r"\bnative_decide\b", stripped), f"native_decide in {rel}")
            self.assertIn("set_option autoImplicit false", stripped, f"autoImplicit guard missing in {rel}")

        s079 = strip_lean_comments_and_strings(
            (REPO_ROOT / "formal/Pnv079UniquePosIntFaithful.lean").read_text(encoding="utf-8")
        )
        self.assertIn("theorem pnv_079_faithful", s079)
        self.assertIn("theorem pnv_079_faithful_nat_sub", s079)
        self.assertIn("theorem pnv_079_nested_exists_unique_weaker", s079)
        self.assertIn("theorem even_divisor_lt_64", s079)
        self.assertIn("∃! p : Nat × Nat", s079)
        self.assertIn("theorem pnv_079_faithful_explicit_pair_uniqueness", s079)

        s092 = strip_lean_comments_and_strings(
            (REPO_ROOT / "formal/Pnv092SubspaceUnionIff.lean").read_text(encoding="utf-8")
        )
        self.assertIn("theorem pnv_092_faithful", s092)
        self.assertIn("theorem pnv_092_join_carrier_iff", s092)
        self.assertIn("theorem pnv_092_join_eq_or_iff", s092)
        self.assertIn("theorem pnv_092_union_subspace_iff_join_eq_or", s092)
        self.assertIn("↔", s092)
        self.assertIn("W₁ ⊔ W₂", s092)

        s073_full = (REPO_ROOT / "formal/Pnv073SylowOrder56Faithful.lean").read_text(encoding="utf-8")
        s073 = strip_lean_comments_and_strings(s073_full)
        self.assertIn("6ebcce37335bcb6bca64596e5d57bb3035648030", s073_full)
        self.assertIn("theorem pnv_073_unfaithful_trivial_at_p3", s073)
        self.assertIn("theorem pnv_073_faithful", s073)
        self.assertIn("p ∣ Fintype.card G", s073)
        self.assertIn("p ∣ 56", s073)

        doc_text = (REPO_ROOT / "docs/LEAN_SADAKAT_DUZELTME_PNV079_092_073.md").read_text(encoding="utf-8")
        self.assertIn("lean-sadakat-duzeltme", doc_text)

    def test_02_pure_init_companion_structure_and_optional_kernel_compile(self) -> None:
        pure_path = REPO_ROOT / "formal/LeanSadakatPnv079Pnv092Pnv073PureInit.lean"
        stripped = strip_lean_comments_and_strings(pure_path.read_text(encoding="utf-8"))
        self.assertIsNone(re.search(r"(?m)^\s*import\s+", stripped))
        for thm in (
            "theorem even_divisor_lt_64_pure",
            "theorem odd_divisor_lt_64_pure",
            "theorem pnv_079_pure_faithful",
            "theorem pnv_079_nested_unique_not_pair_unique",
            "theorem pnv_092_pure_noncontainment_obstruction",
            "theorem pnv_092_pure_containment_union_closed",
            "theorem pnv_073_sylow56_counting_dichotomy",
        ):
            self.assertIn(thm, stripped)
        if os.environ.get("LEAN_SADAKAT_SPAWN_KERNEL") != "1":
            return
        lean_bin = shutil.which("lean")
        if lean_bin is None:
            candidate = pathlib.Path.home() / ".elan" / "bin" / "lean"
            if candidate.is_file():
                lean_bin = str(candidate)
        if lean_bin is None:
            return
        with tempfile.TemporaryDirectory(prefix="lean_sadakat_pure_") as tmp_dir:
            staged = pathlib.Path(tmp_dir) / "LeanSadakatPnv079Pnv092Pnv073PureInit.lean"
            shutil.copyfile(pure_path, staged)
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(staged)],
                cwd=tmp_dir,
                capture_output=True,
                text=True,
                timeout=90,
                check=False,
            )
        self.assertEqual(proc.returncode, 0, msg=(proc.stdout or "") + (proc.stderr or ""))
        self.assertEqual(proc.stderr.strip(), "")
        self.assertNotIn("sorryAx", proc.stdout)
        self.assertNotIn("Classical.choice", proc.stdout)

    def test_03_pnv079_independent_uniqueness_and_truncation_audit(self) -> None:
        even_cands = [a for a in range(1, 2003) if 2002 % a == 0 and 2002 % (a + 1) == 0]
        odd_cands = [a for a in range(1, 2003) if 2002 % a == 0 and 2000 % (a + 1) == 0]
        self.assertEqual(even_cands, [1, 13])
        self.assertEqual(odd_cands, [1, 7])

        max_even_bound = max(a for a in range(1, 500) if a * (a + 1) <= 2002)
        max_odd_bound = max(a for a in range(1, 500) if a * (a + 1) <= 2002 + 2 * a)
        self.assertEqual(max_even_bound, 44)
        self.assertEqual(max_odd_bound, 45)

        exact_hits: List[Tuple[int, int]] = []
        for a in range(1, 2003):
            for n in range(1, 18):
                val = (a ** (n + 1)) - ((a + 1) ** n)
                if val == 2001:
                    exact_hits.append((a, n))
                elif a >= 2 and n >= 4 and val > 2001 and a > 20:
                    break
        self.assertEqual(exact_hits, [(13, 2)])
        self.assertEqual(13 ** 3 - 14 ** 2, 2001)

        nat_trunc_1_1 = max(0, (1 ** 2) - (2 ** 1))
        int_exact_1_1 = (1 ** 2) - (2 ** 1)
        self.assertEqual(nat_trunc_1_1, 0)
        self.assertEqual(int_exact_1_1, -1)

    def test_04_pnv092_exhaustive_f2_3_f3_2_f5_2_truth_tables(self) -> None:
        for p, dim, exp_sub, exp_true in ((2, 3, 16, 116), (3, 2, 6, 24), (5, 2, 8, 34)):
            subs = enumerate_subspaces_fq(p, dim)
            self.assertEqual(len(subs), exp_sub)
            true_cnt = 0
            for w1 in subs:
                for w2 in subs:
                    union_set = w1 | w2
                    join_set = span_join_fq(w1, w2, p, dim)
                    cond_union_subspace = is_subspace_fq(union_set, p, dim)
                    cond_join_carrier = join_set == union_set
                    cond_join_absorb = (join_set == w1) or (join_set == w2)
                    cond_contain = w1.issubset(w2) or w2.issubset(w1)
                    self.assertEqual(cond_union_subspace, cond_contain)
                    self.assertEqual(cond_join_carrier, cond_contain)
                    self.assertEqual(cond_join_absorb, cond_contain)
                    if cond_contain:
                        true_cnt += 1
            self.assertEqual(true_cnt, exp_true)
            bot = subs[0]
            top = subs[-1]
            join_bt = span_join_fq(bot, top, p, dim)
            self.assertTrue((join_bt == bot) or (join_bt == top))
            self.assertFalse(bot.issubset(top) and top.issubset(bot))

    def test_05_pnv073_order56_frobenius_dihedral_and_a5_vacuity(self) -> None:
        def step_t(v: Tuple[int, int, int]) -> Tuple[int, int, int]:
            return (v[2], v[0] ^ v[2], v[1])

        def act_t(k: int, v: Tuple[int, int, int]) -> Tuple[int, int, int]:
            cur = v
            for _ in range(k % 7):
                cur = step_t(cur)
            return cur

        f2_3 = list(itertools.product((0, 1), repeat=3))
        for v in f2_3:
            self.assertEqual(act_t(7, v), v)
            if v != (0, 0, 0):
                orbit = {act_t(k, v) for k in range(7)}
                self.assertEqual(len(orbit), 7)

        frob_elems = [(v, k) for v in f2_3 for k in range(7)]
        self.assertEqual(len(frob_elems), 56)

        def frob_mul(
            x: Tuple[Tuple[int, int, int], int],
            y: Tuple[Tuple[int, int, int], int],
        ) -> Tuple[Tuple[int, int, int], int]:
            w = act_t(x[1], y[0])
            v_sum = (x[0][0] ^ w[0], x[0][1] ^ w[1], x[0][2] ^ w[2])
            return (v_sum, (x[1] + y[1]) % 7)

        def frob_inv(x: Tuple[Tuple[int, int, int], int]) -> Tuple[Tuple[int, int, int], int]:
            k_inv = (-x[1]) % 7
            return (act_t(k_inv, x[0]), k_inv)

        ident = ((0, 0, 0), 0)
        order7_elems = [
            g for g in frob_elems if g != ident and frob_mul(g, frob_mul(g, frob_mul(g, frob_mul(g, frob_mul(g, frob_mul(g, g)))))) == ident
        ]
        self.assertEqual(len(order7_elems), 48)
        sylow7_subgroups: Set[FrozenSet[Tuple[Tuple[int, int, int], int]]] = set()
        for g in order7_elems:
            cur = ident
            cyc = []
            for _ in range(7):
                cyc.append(cur)
                cur = frob_mul(cur, g)
            sylow7_subgroups.add(frozenset(cyc))
        self.assertEqual(len(sylow7_subgroups), 8)
        for q in sylow7_subgroups:
            is_norm = all(
                frob_mul(frob_mul(x, h), frob_inv(x)) in q
                for x in frob_elems
                for h in q
            )
            self.assertFalse(is_norm)

        sylow2_unique = frozenset((v, 0) for v in f2_3)
        self.assertEqual(len(sylow2_unique), 8)
        is_sylow2_norm = all(
            frob_mul(frob_mul(x, h), frob_inv(x)) in sylow2_unique
            for x in frob_elems
            for h in sylow2_unique
        )
        self.assertTrue(is_sylow2_norm)

        d28c2 = [(r, s, c) for r in range(14) for s in (0, 1) for c in (0, 1)]
        self.assertEqual(len(d28c2), 56)

        def d_mul(x: Tuple[int, int, int], y: Tuple[int, int, int]) -> Tuple[int, int, int]:
            sign = -1 if x[1] == 1 else 1
            return ((x[0] + sign * y[0]) % 14, x[1] ^ y[1], x[2] ^ y[2])

        def d_inv(x: Tuple[int, int, int]) -> Tuple[int, int, int]:
            if x[1] == 0:
                return ((-x[0]) % 14, 0, x[2])
            return (x[0], 1, x[2])

        sylow7_d = frozenset((2 * k % 14, 0, 0) for k in range(7))
        self.assertEqual(len(sylow7_d), 7)
        self.assertTrue(
            all(d_mul(d_mul(x, h), d_inv(x)) in sylow7_d for x in d28c2 for h in sylow7_d)
        )
        sylow2_d_all: Set[FrozenSet[Tuple[int, int, int]]] = set()
        for a in range(7):
            sub8 = frozenset([
                (0, 0, 0), (7, 0, 0),
                (2 * a % 14, 1, 0), ((2 * a + 7) % 14, 1, 0),
                (0, 0, 1), (7, 0, 1),
                (2 * a % 14, 1, 1), ((2 * a + 7) % 14, 1, 1),
            ])
            self.assertTrue(all(d_mul(u, v) in sub8 for u in sub8 for v in sub8))
            self.assertFalse(all(d_mul(d_mul(x, h), d_inv(x)) in sub8 for x in d28c2 for h in sub8))
            sylow2_d_all.add(sub8)
        self.assertEqual(len(sylow2_d_all), 7)

        def perm_sign(perm: Tuple[int, ...]) -> int:
            inv_cnt = sum(
                1
                for i in range(len(perm))
                for j in range(i + 1, len(perm))
                if perm[i] > perm[j]
            )
            return -1 if (inv_cnt % 2) else 1

        a5 = [p for p in itertools.permutations(range(5)) if perm_sign(p) == 1]
        self.assertEqual(len(a5), 60)
        self.assertNotEqual(60 % 7, 0)
        self.assertNotEqual(56 % 3, 0)


if __name__ == "__main__":
    unittest.main()
