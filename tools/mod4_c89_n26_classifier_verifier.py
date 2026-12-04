"""
Stdlib-only verifier and canonical tree-of-lobes classifier for 2-connected and
connected subcubic (0 mod 4)-free graphs with c(G) = 10n - 7e in {7, 8, 9}.
Package: STRAT-234E94B0E9 (KONU-4-ONCU-ARGE-VITRIN).
"""
from __future__ import annotations

import hashlib
import json
from collections import Counter, deque
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS_JSON = REPO_ROOT / "data" / "mod4_c89_n26_classification_witnesses.json"

KNOWN_9_LOBES: List[Tuple[str, str]] = [
    ("K3", "Bw"),
    ("H7", "FCZTO"),
    ("H7p", "FCptO"),
    ("G10", "IK?G`LIb?"),
    ("H12", "K???hKwQCWWA"),
    ("H12p", "K??GhGpQCOwO"),
    ("H17", "P????CDAGQAOG`KAG_CG@oC?"),
    ("H17p", "P?????BAGYAOG`KCG_CG@oO?"),
    ("H17pp", "P?????@AgYAOG`KGG_CG@oO?"),
]


def decode_graph6(s: str) -> Tuple[int, List[List[int]]]:
    s = s.strip()
    data = [ord(c) - 63 for c in s]
    n = data[0]
    bits: List[int] = []
    for x in data[1:]:
        for k in range(5, -1, -1):
            bits.append((x >> k) & 1)
    adj = [set() for _ in range(n)]
    idx = 0
    for v in range(1, n):
        for u in range(v):
            if bits[idx]:
                adj[u].add(v)
                adj[v].add(u)
            idx += 1
    return n, [sorted(a) for a in adj]


def encode_graph6(n: int, adj: List[List[int]]) -> str:
    edges = set()
    for u in range(n):
        for v in adj[u]:
            if u < v:
                edges.add((u, v))
    bits: List[int] = []
    for v in range(1, n):
        for u in range(v):
            bits.append(1 if (u, v) in edges else 0)
    while len(bits) % 6 != 0:
        bits.append(0)
    out = [chr(n + 63)]
    for i in range(0, len(bits), 6):
        val = 0
        for b in bits[i : i + 6]:
            val = (val << 1) | b
        out.append(chr(val + 63))
    return "".join(out)


def is_connected(n: int, adj: List[List[int]]) -> bool:
    if n == 0:
        return True
    vis = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in vis:
                vis.add(w)
                q.append(w)
    return len(vis) == n


def find_bridges_and_articulations(n: int, adj: List[List[int]]):
    disc = [-1] * n
    low = [0] * n
    parent = [-1] * n
    timer = [0]
    bridges: List[Tuple[int, int]] = []
    arts = set()

    def dfs(u: int) -> None:
        disc[u] = low[u] = timer[0]
        timer[0] += 1
        children = 0
        for v in adj[u]:
            if disc[v] == -1:
                children += 1
                parent[v] = u
                dfs(v)
                low[u] = min(low[u], low[v])
                if low[v] > disc[u]:
                    bridges.append((min(u, v), max(u, v)))
                if parent[u] == -1 and children > 1:
                    arts.add(u)
                if parent[u] != -1 and low[v] >= disc[u]:
                    arts.add(u)
            elif v != parent[u]:
                low[u] = min(low[u], disc[v])

    for i in range(n):
        if disc[i] == -1:
            dfs(i)
    return sorted(bridges), sorted(arts)


def is_2_connected(n: int, adj: List[List[int]]) -> bool:
    if n < 3 or not is_connected(n, adj):
        return False
    bridges, arts = find_bridges_and_articulations(n, adj)
    return len(bridges) == 0 and len(arts) == 0


def exact_girth(n: int, adj: List[List[int]]) -> int:
    best = 10**9
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best:
                continue
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    cyc = dist[u] + dist[v] + 1
                    if cyc < best:
                        best = cyc
    return best if best < 10**9 else 0


def has_0_mod_4_cycle(n: int, adj: List[List[int]]) -> bool:
    for s in range(n):
        def dfs(v: int, vis: int, length: int) -> bool:
            for w in adj[v]:
                if w == s:
                    if length >= 2 and (length + 1) % 4 == 0:
                        return True
                elif w > s and not ((vis >> w) & 1):
                    if dfs(w, vis | (1 << w), length + 1):
                        return True
            return False

        if dfs(s, 1 << s, 0):
            return True
    return False


def wl_colors(n: int, adj: List[List[int]], rounds: int = 8) -> List[int]:
    col = [len(adj[v]) for v in range(n)]
    for _ in range(rounds):
        sigs = [(col[v], tuple(sorted(col[w] for w in adj[v]))) for v in range(n)]
        uniq = {s: i for i, s in enumerate(sorted(set(sigs)))}
        new_col = [uniq[s] for s in sigs]
        if new_col == col:
            break
        col = new_col
    return col


def are_isomorphic(n1: int, adj1: List[List[int]], n2: int, adj2: List[List[int]]) -> bool:
    if n1 != n2:
        return False
    if sum(len(a) for a in adj1) != sum(len(a) for a in adj2):
        return False
    c1 = wl_colors(n1, adj1)
    c2 = wl_colors(n2, adj2)
    if Counter(c1) != Counter(c2):
        return False
    adj1_set = [set(a) for a in adj1]
    adj2_set = [set(a) for a in adj2]
    cnt1 = Counter(c1)
    order = sorted(range(n1), key=lambda v: (cnt1[c1[v]], v))
    c2_buckets: Dict[int, List[int]] = {}
    for v, col in enumerate(c2):
        c2_buckets.setdefault(col, []).append(v)
    mapping = [-1] * n1
    used = [False] * n2

    def bt(idx: int) -> bool:
        if idx == n1:
            return True
        u = order[idx]
        for v in c2_buckets[c1[u]]:
            if used[v]:
                continue
            ok = True
            for prev_idx in range(idx):
                pu = order[prev_idx]
                pv = mapping[pu]
                if (pu in adj1_set[u]) != (pv in adj2_set[v]):
                    ok = False
                    break
            if ok:
                mapping[u] = v
                used[v] = True
                if bt(idx + 1):
                    return True
                used[v] = False
                mapping[u] = -1
        return False

    return bt(0)


def build_lobe_db():
    db = {}
    for name, g6 in KNOWN_9_LOBES:
        n, adj = decode_graph6(g6)
        e = sum(len(a) for a in adj) // 2
        db[name] = {
            "name": name,
            "g6": g6,
            "n": n,
            "e": e,
            "t": sum(1 for a in adj if len(a) == 2),
            "c": 10 * n - 7 * e,
            "mu": 7 * n - 5 * e,
            "adj": adj,
        }
    return db


def decompose_into_known_lobes(n: int, adj: List[List[int]], lobe_db: Dict):
    bridges, arts = find_bridges_and_articulations(n, adj)
    bset = set(bridges)
    adj_nb = [[] for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            if (min(u, v), max(u, v)) not in bset:
                adj_nb[u].append(v)
    vis = [False] * n
    lobe_names: List[str] = []
    for s in range(n):
        if vis[s]:
            continue
        comp = []
        q = [s]
        vis[s] = True
        while q:
            u = q.pop()
            comp.append(u)
            for v in adj_nb[u]:
                if not vis[v]:
                    vis[v] = True
                    q.append(v)
        comp.sort()
        idx_map = {v: i for i, v in enumerate(comp)}
        cn = len(comp)
        cadj = [sorted(idx_map[v] for v in adj_nb[u]) for u in comp]
        matched = None
        for nm, L in lobe_db.items():
            if L["n"] == cn and are_isomorphic(cn, cadj, L["n"], L["adj"]):
                matched = nm
                break
        if matched is None:
            return len(bridges), len(arts), None
        lobe_names.append(matched)
    return len(bridges), len(arts), sorted(lobe_names)


def verify_witness_json(path: Path = DEFAULT_WITNESS_JSON) -> Dict:
    raw = json.loads(path.read_text(encoding="utf-8"))
    payload = raw["payload"]
    expected_sha = raw["payload_sha256"]
    actual_sha = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    sha_ok = actual_sha == expected_sha

    lobe_db = build_lobe_db()
    lobes_ok = True
    for item in payload["known_9_lobes"]:
        n, adj = decode_graph6(item["g6"])
        e = sum(len(a) for a in adj) // 2
        if not (
            encode_graph6(n, adj) == item["g6"]
            and n == item["n"]
            and e == item["e"]
            and 10 * n - 7 * e == item["c"]
            and 7 * n - 5 * e == item["mu"]
            and exact_girth(n, adj) == 3
            and is_2_connected(n, adj)
            and not has_0_mod_4_cycle(n, adj)
        ):
            lobes_ok = False
            break

    n26_list = payload["extension_n26_c8_full"]["witnesses"]
    n26_ok = len(n26_list) == 138
    g6_seen = set()
    for g6, exp_lobes in n26_list:
        if g6 in g6_seen:
            n26_ok = False
            break
        g6_seen.add(g6)
        n, adj = decode_graph6(g6)
        e = sum(len(a) for a in adj) // 2
        nb, _, lobes = decompose_into_known_lobes(n, adj, lobe_db)
        if not (
            n == 26
            and e == 36
            and 10 * n - 7 * e == 8
            and 7 * n - 5 * e == 2
            and exact_girth(n, adj) == 3
            and not is_2_connected(n, adj)
            and nb == 2
            and lobes == exp_lobes
            and not has_0_mod_4_cycle(n, adj)
        ):
            n26_ok = False
            break

    return {
        "verified": sha_ok and lobes_ok and n26_ok,
        "payload_sha256_ok": sha_ok,
        "known_9_lobes_ok": lobes_ok,
        "n26_138_witnesses_ok": n26_ok,
        "n26_count": len(n26_list),
        "n31_total": payload["extension_n31_c9_summary"]["total_connected_subcubic_mod4_free"],
        "n33_total": payload["extension_n33_c8_summary"]["total_connected_subcubic_mod4_free"],
    }
