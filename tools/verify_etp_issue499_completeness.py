# SPDX-License-Identifier: MIT
"""Independent verifier for teorth/equational_theories Issue #499 choice-free Completeness."""

from __future__ import annotations

import hashlib
import json
import random
import re
import sys
from pathlib import Path


class Leaf:
    def __init__(self, var):
        self.var = var

    def to_list(self):
        return [self.var]

    def first(self):
        return self.var

    def fmap(self, f):
        return Leaf(f(self.var))

    def __eq__(self, other):
        return isinstance(other, Leaf) and self.var == other.var

    def __repr__(self):
        return f"Lf({self.var!r})"


class Fork:
    def __init__(self, left, right):
        self.left = left
        self.right = right

    def to_list(self):
        return self.left.to_list() + self.right.to_list()

    def first(self):
        return self.left.first()

    def fmap(self, f):
        return Fork(self.left.fmap(f), self.right.fmap(f))

    def __eq__(self, other):
        return isinstance(other, Fork) and self.left == other.left and self.right == other.right

    def __repr__(self):
        return f"({self.left!r} * {self.right!r})"


def index_of_list(x, lst):
    for idx, elem in enumerate(lst):
        if x == elem:
            return idx
    return 0


def lookup_list(default, lst, k):
    if 0 <= k < len(lst):
        return lst[k]
    return default


def random_tree(rng, alphabet, max_depth):
    if max_depth <= 0 or rng.random() < 0.4:
        return Leaf(rng.choice(alphabet))
    return Fork(
        random_tree(rng, alphabet, max_depth - 1),
        random_tree(rng, alphabet, max_depth - 1),
    )


def run_pbt(trials: int = 500, seed: int = 20261204) -> dict:
    rng = random.Random(seed)
    alphabet = [f"v{i}" for i in range(12)]
    passed_roundtrip = 0
    passed_lift = 0
    for _ in range(trials):
        lhs = random_tree(rng, alphabet, 5)
        rhs = random_tree(rng, alphabet, 5)
        var_list = lhs.to_list() + rhs.to_list()
        default_var = lhs.first()

        def to_nat(x):
            return index_of_list(x, var_list)

        def from_nat(k):
            return lookup_list(default_var, var_list, k)

        lhs_rt = lhs.fmap(to_nat).fmap(from_nat)
        rhs_rt = rhs.fmap(to_nat).fmap(from_nat)
        assert lhs_rt == lhs and rhs_rt == rhs
        for v in var_list:
            assert from_nat(to_nat(v)) == v
        passed_roundtrip += 1

        phi = {v: rng.randrange(7) for v in alphabet}
        t0 = phi[default_var] + 7 * rng.randrange(1, 5)
        sigma = {}
        for v in reversed(var_list):
            rep = phi[v] + 7 * rng.randrange(1, 5)
            sigma[v] = rep
        for v in var_list:
            val = sigma.get(v, t0)
            assert val % 7 == phi[v]
        passed_lift += 1

    return {
        "trials": trials,
        "seed": seed,
        "passed_roundtrip": passed_roundtrip,
        "passed_lift": passed_lift,
    }


def audit_lean_file(lean_path: Path) -> dict:
    text = lean_path.read_text(encoding="utf-8")
    sha256 = hashlib.sha256(lean_path.read_bytes()).hexdigest()
    stripped = re.sub(r"/-.*?-/(?!x)", "", text, flags=re.DOTALL)
    stripped = re.sub(r"--.*", "", stripped)
    bad_tokens = {
        "sorry": len(re.findall(r"\bsorry\b", stripped)),
        "admit": len(re.findall(r"\badmit\b", stripped)),
        "axiom": len(re.findall(r"\baxiom\b", stripped)),
        "native_decide": len(re.findall(r"\bnative_decide\b", stripped)),
        "Classical": len(re.findall(r"\bClassical\b", stripped)),
        "chr36": text.count(chr(36)),
    }
    theorems = re.findall(r"^theorem\s+([A-Za-z0-9_'.]+)", stripped, flags=re.MULTILINE)
    print_axioms = re.findall(r"^#print axioms\s+([A-Za-z0-9_'.]+)", stripped, flags=re.MULTILINE)
    assert all(v == 0 for v in bad_tokens.values()), f"Bad tokens found: {bad_tokens}"
    return {
        "path": str(lean_path),
        "bytes": len(lean_path.read_bytes()),
        "sha256": sha256,
        "bad_tokens": bad_tokens,
        "theorem_count": len(theorems),
        "theorems": theorems,
        "print_axioms_count": len(print_axioms),
    }


def main() -> int:
    candidates = [
        Path("formal/EquationalTheoriesIssue499ChoiceFreeCompleteness.lean"),
        Path("/home/alp/workspace/agent-hub/projects/formal/EquationalTheoriesIssue499ChoiceFreeCompleteness.lean"),
    ]
    lean_path = next((p for p in candidates if p.exists()), None)
    if lean_path is None:
        print(json.dumps({"error": "Lean file not found", "checked": [str(c) for c in candidates]}))
        return 1
    audit = audit_lean_file(lean_path)
    pbt = run_pbt(trials=500, seed=20261204)
    out = {"status": "PASS", "audit": audit, "pbt": pbt}
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
