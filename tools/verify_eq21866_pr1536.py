"""Independent finite-magma verifier for teorth/equational_theories PR #1536.

Checks the four order-five Austin-law dual pairs (21714/24200, 21864/24199,
21865/24197, 21866/24201) exhaustively across all magmas of order n=1,2,3.
"""
from __future__ import annotations
import itertools
import json

LAWS = ("21714", "24200", "21864", "24199", "21865", "24197", "21866", "24201")
DUAL_PAIRS = (("21714", "24200"), ("21864", "24199"), ("21865", "24197"), ("21866", "24201"))


def dual_table(table: list[list[int]]) -> list[list[int]]:
    n = len(table)
    return [[table[j][i] for j in range(n)] for i in range(n)]


def check_law(table: list[list[int]], law: str) -> bool:
    n = len(table)
    if law == "21714":
        for x in range(n):
            for y in range(n):
                t1 = table[y][table[y][x]]
                for z in range(n):
                    if x != table[t1][table[x][table[x][z]]]:
                        return False
        return True
    if law == "21864":
        for x in range(n):
            for y in range(n):
                t2 = table[x][table[x][y]]
                for z in range(n):
                    if x != table[table[y][table[z][x]]][t2]:
                        return False
        return True
    if law == "21865":
        for x in range(n):
            for y in range(n):
                for z in range(n):
                    if x != table[table[y][table[z][x]]][table[x][table[x][z]]]:
                        return False
        return True
    if law == "21866":
        for x in range(n):
            for y in range(n):
                for z in range(n):
                    t1 = table[y][table[z][x]]
                    for w in range(n):
                        if x != table[t1][table[x][table[x][w]]]:
                            return False
        return True
    if law == "24200":
        for x in range(n):
            for y in range(n):
                t1 = table[table[y][x]][x]
                for z in range(n):
                    if x != table[t1][table[table[x][z]][z]]:
                        return False
        return True
    if law == "24199":
        for x in range(n):
            for y in range(n):
                t1 = table[table[y][x]][x]
                for z in range(n):
                    if x != table[t1][table[table[x][z]][y]]:
                        return False
        return True
    if law == "24197":
        for x in range(n):
            for y in range(n):
                t1 = table[table[y][x]][x]
                for z in range(n):
                    if x != table[t1][table[table[x][y]][z]]:
                        return False
        return True
    if law == "24201":
        for x in range(n):
            for y in range(n):
                t1 = table[table[y][x]][x]
                for z in range(n):
                    for w in range(n):
                        if x != table[t1][table[table[x][z]][w]]:
                            return False
        return True
    raise ValueError(f"Unknown law: {law}")


def scan_order(n: int) -> dict[str, object]:
    counts = {law: 0 for law in LAWS}
    total = 0
    for flat in itertools.product(range(n), repeat=n * n):
        total += 1
        table = [list(flat[i * n : (i + 1) * n]) for i in range(n)]
        for law in LAWS:
            if check_law(table, law):
                counts[law] += 1
    return {"order": n, "total_magmas": total, "models": counts}


def main() -> int:
    report = {f"n={n}": scan_order(n) for n in (1, 2, 3)}
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
