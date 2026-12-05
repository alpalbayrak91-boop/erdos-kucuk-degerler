"""Independent finite-magma verifier for teorth/equational_theories PR #1536
(Order-5 Austin law dual pairs: E21714/24200, E21864/24199, E21865/24197, E21866/24201).
"""
import itertools
import json
import time


def check_E21714(op, n):
    for x in range(n):
        for y in range(n):
            lhs_l = op[y][op[y][x]]
            for z in range(n):
                if x != op[lhs_l][op[x][op[x][z]]]:
                    return False
    return True


def check_E24200(op, n):
    for x in range(n):
        for y in range(n):
            lhs_l = op[op[y][x]][x]
            for z in range(n):
                if x != op[lhs_l][op[op[x][z]][z]]:
                    return False
    return True


def check_E21864(op, n):
    for x in range(n):
        for y in range(n):
            rhs = op[x][op[x][y]]
            for z in range(n):
                if x != op[op[y][op[z][x]]][rhs]:
                    return False
    return True


def check_E24199(op, n):
    for x in range(n):
        for y in range(n):
            lhs_l = op[op[y][x]][x]
            for z in range(n):
                if x != op[lhs_l][op[op[x][z]][y]]:
                    return False
    return True


def check_E21865(op, n):
    for x in range(n):
        for z in range(n):
            rhs = op[x][op[x][z]]
            zx = op[z][x]
            for y in range(n):
                if x != op[op[y][zx]][rhs]:
                    return False
    return True


def check_E24197(op, n):
    for x in range(n):
        for y in range(n):
            lhs_l = op[op[y][x]][x]
            xy = op[x][y]
            for z in range(n):
                if x != op[lhs_l][op[xy][z]]:
                    return False
    return True


def check_E21866(op, n):
    for x in range(n):
        for y in range(n):
            for z in range(n):
                lhs_l = op[y][op[z][x]]
                for w in range(n):
                    if x != op[lhs_l][op[x][op[x][w]]]:
                        return False
    return True


def check_E24201(op, n):
    for x in range(n):
        for y in range(n):
            lhs_l = op[op[y][x]][x]
            for z in range(n):
                xz = op[x][z]
                for w in range(n):
                    if x != op[lhs_l][op[xz][w]]:
                        return False
    return True


def check_GF_id(op, n):
    for a in range(n):
        for b in range(n):
            u = op[a][op[a][b]]
            v = op[b][op[b][a]]
            if op[v][u] != a or op[u][v] != b:
                return False
    return True


def check_FG_id(op, n):
    for u in range(n):
        for v in range(n):
            a = op[v][u]
            b = op[u][v]
            if op[a][op[a][b]] != u or op[b][op[b][a]] != v:
                return False
    return True


CHECKERS = [
    ("E21714", check_E21714),
    ("E24200", check_E24200),
    ("E21864", check_E21864),
    ("E24199", check_E24199),
    ("E21865", check_E21865),
    ("E24197", check_E24197),
    ("E21866", check_E21866),
    ("E24201", check_E24201),
]


def run_scan(orders=(1, 2, 3)):
    report = {}
    for n in orders:
        t0 = time.time()
        counts = {name: 0 for name, _ in CHECKERS}
        gf_count = 0
        fg_match = True
        for flat in itertools.product(range(n), repeat=n * n):
            op = [flat[i * n : (i + 1) * n] for i in range(n)]
            for name, fn in CHECKERS:
                if fn(op, n):
                    counts[name] += 1
            if check_GF_id(op, n):
                gf_count += 1
                if not check_FG_id(op, n):
                    fg_match = False
        report[str(n)] = {
            "total_magmas": n ** (n * n),
            "equation_models": counts,
            "gf_id_models": gf_count,
            "all_gf_satisfy_fg": fg_match,
            "elapsed_s": round(time.time() - t0, 4),
        }
    return report


if __name__ == "__main__":
    res = run_scan((1, 2, 3))
    print(json.dumps(res, indent=2))
    assert all(v == 1 for v in res["1"]["equation_models"].values())
    assert all(v == 0 for v in res["2"]["equation_models"].values())
    assert all(v == 0 for v in res["3"]["equation_models"].values())
    assert res["2"]["gf_id_models"] == 0 and res["3"]["gf_id_models"] == 0
