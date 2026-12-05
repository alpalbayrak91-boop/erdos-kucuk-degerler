# SPDX-License-Identifier: MIT
"""Independent verifier for teorth/equational_theories Issue #1517 (E677 -> E255 under ConjClosed/LeftComm)."""

from __future__ import annotations

from dataclasses import dataclass
import json
import math


@dataclass(frozen=True)
class LinearE677Model:
    n: int
    a: int
    b: int
    left_comm: bool
    conj_closed: bool
    e255: bool
    faithful_left: bool
    quandle_idemp: bool
    quandle_ldist: bool
    fixer_count: int


def op_linear(n: int, a: int, b: int, x: int, y: int) -> int:
    return (a * x + b * y) % n


def is_linear_e677(n: int, a: int, b: int) -> bool:
    # x = y * (x * ((y*x)*y)) in Z/nZ reduces identically to:
    # coeff(x) = a*b + a*b^3 == 1 (mod n), coeff(y) = a + a^2*b^2 + b^3 == 0 (mod n)
    return ((a * b + a * (b ** 3)) % n == 1 % n) and (
        (a + a * a * b * b + (b ** 3)) % n == 0
    )


def verify_linear_model(n: int, a: int, b: int) -> LinearE677Model:
    if n < 2:
        raise ValueError("n must be >= 2")
    # Direct table verification of E677, E255, LeftCancel, LeftComm, ConjClosed, Quandle axioms
    rows = [tuple(op_linear(n, a, b, u, z) for z in range(n)) for u in range(n)]
    row_to_idx = {r: i for i, r in enumerate(rows)}
    faithful_left = len(row_to_idx) == n

    e677_ok = all(
        op_linear(
            n, a, b, y, op_linear(n, a, b, x, op_linear(n, a, b, op_linear(n, a, b, y, x), y))
        ) == x
        for x in range(n)
        for y in range(n)
    )
    if not e677_ok:
        raise AssertionError(f"Linear model ({n}, {a}, {b}) failed direct E677 check")

    e255_ok = all(
        op_linear(n, a, b, op_linear(n, a, b, op_linear(n, a, b, x, x), x), x) == x
        for x in range(n)
    )
    left_comm = all(
        op_linear(n, a, b, u, op_linear(n, a, b, v, z))
        == op_linear(n, a, b, v, op_linear(n, a, b, u, z))
        for u in range(n)
        for v in range(n)
        for z in range(n)
    )

    # Compute conjugation map phi[u][v] = c such that L_c(L_u(z)) = L_u(L_v(z))
    phi = [[-1] * n for _ in range(n)]
    conj_closed = True
    for u in range(n):
        inv_u = [0] * n
        for z, val in enumerate(rows[u]):
            inv_u[val] = z
        for v in range(n):
            comp = tuple(rows[u][rows[v][inv_u[w]]] for w in range(n))
            if comp not in row_to_idx:
                conj_closed = False
            else:
                phi[u][v] = row_to_idx[comp]

    quandle_idemp = conj_closed and all(phi[u][u] == u for u in range(n))
    quandle_ldist = conj_closed and all(
        phi[u][phi[v][w]] == phi[phi[u][v]][phi[u][w]]
        for u in range(n)
        for v in range(n)
        for w in range(n)
    )
    fixer_count = sum(1 for u in range(n) for x in range(n) if rows[u][x] == x)

    return LinearE677Model(
        n=n,
        a=a,
        b=b,
        left_comm=left_comm,
        conj_closed=conj_closed,
        e255=e255_ok,
        faithful_left=faithful_left,
        quandle_idemp=quandle_idemp,
        quandle_ldist=quandle_ldist,
        fixer_count=fixer_count,
    )


def scan_linear_e677(max_n: int = 30) -> list[LinearE677Model]:
    out: list[LinearE677Model] = []
    for n in range(2, max_n + 1):
        for a in range(n):
            for b in range(n):
                if math.gcd(b, n) == 1 and is_linear_e677(n, a, b):
                    out.append(verify_linear_model(n, a, b))
    return out


if __name__ == "__main__":
    models = scan_linear_e677(30)
    summary = {
        "max_n": 30,
        "total_linear_e677": len(models),
        "all_conj_closed": all(m.conj_closed for m in models),
        "all_e255": all(m.e255 for m in models),
        "all_faithful_left": all(m.faithful_left for m in models),
        "all_quandle_idemp": all(m.quandle_idemp for m in models),
        "all_quandle_ldist": all(m.quandle_ldist for m in models),
        "left_comm_models": [(m.n, m.a, m.b) for m in models if m.left_comm],
        "non_comm_models_count": sum(1 for m in models if not m.left_comm),
    }
    print(json.dumps(summary, indent=2))
