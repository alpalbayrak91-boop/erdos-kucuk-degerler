#!/usr/bin/env python3
"""Exact 2D Square-Lattice HP Protein Folding Census & Fold-Switching Selection Rule Verifier.

Enumerates all directed 2D self-avoiding walks (SAWs) modulo D4 (rotations/reflections)
for chain lengths L = 4..13 (default), identifies all designing sequences (unique ground
state conformations), computes evolutionary islands iso(L) and single-mutation fold-switching
bridges FS_edge(L), and verifies the universal interior & endpoint selection rules proved in
formal/HPFoldSwitchingSelectionRule.lean.

References:
- Lau & Dill (1989), Macromolecules 22, 3986-3997.
- Bornberg-Bauer & Chan (1999), PNAS 96(19), 10689-10694, doi:10.1073/pnas.96.19.10689.
- Irback & Troein (2002), J. Biol. Phys. 28, 1-15, arXiv:cond-mat/0201009.
- Holzgrafe, Irback & Troein (2011), J. Chem. Phys. 135, 195101.
"""

from collections import defaultdict
import json
import sys
import time


def enum_saws_2d(L: int):
    """Return (cmap_mult, total_saws) for directed 2D SAWs of length L mod D4."""
    cmap_mult = defaultdict(int)
    total_saws = 0
    visited = {(0, 0): 0, (1, 0): 1}
    path = [(0, 0), (1, 0)]

    def dfs(step: int, turned: bool):
        nonlocal total_saws
        if step == L:
            total_saws += 1
            contacts = []
            for i in range(L):
                x, y = path[i]
                for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    j = visited.get((x + dx, y + dy))
                    if j is not None and j >= i + 3:
                        contacts.append((i, j))
            contacts.sort()
            cmap_mult[tuple(contacts)] += 1
            return
        x, y = path[-1]
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nx, ny = x + dx, y + dy
            if (nx, ny) in visited:
                continue
            if not turned:
                if ny < 0:
                    continue
                nturned = ny > 0
            else:
                nturned = True
            visited[(nx, ny)] = step
            path.append((nx, ny))
            dfs(step + 1, nturned)
            path.pop()
            del visited[(nx, ny)]

    if L <= 2:
        return {(): 1}, 1
    dfs(2, False)
    return cmap_mult, total_saws


def seq_str(s: int, L: int) -> str:
    return "".join("H" if (s >> i) & 1 else "P" for i in range(L))


def contacts_on_seq(cmap, seq: int) -> int:
    return sum(1 for i, j in cmap if ((seq >> i) & 1) and ((seq >> j) & 1))


def site_h_contacts(cmap, seq: int, site: int) -> int:
    cnt = 0
    for i, j in cmap:
        if i == site and ((seq >> j) & 1):
            cnt += 1
        elif j == site and ((seq >> i) & 1):
            cnt += 1
    return cnt


def analyze_length(L: int):
    t0 = time.time()
    cmap_mult, total_saws = enum_saws_2d(L)
    maps = list(cmap_mult.items())
    map_masks = [
        (idx, mult, [(1 << i) | (1 << j) for (i, j) in cmap], len(cmap))
        for idx, (cmap, mult) in enumerate(maps)
    ]
    map_masks.sort(key=lambda x: -x[3])

    native = {}
    native_e = {}
    for s in range(1 << L):
        best_c = -1
        best_mult = 0
        best_idx = -1
        for idx, mult, cmasks, max_c in map_masks:
            if max_c < best_c:
                break
            c = 0
            for m in cmasks:
                if (s & m) == m:
                    c += 1
            if c > best_c:
                best_c, best_mult, best_idx = c, mult, idx
            elif c == best_c:
                best_mult += mult
        if best_mult == 1:
            native[s] = best_idx
            native_e[s] = best_c

    U = len(native)
    D_str = len(set(native.values()))
    iso = 0
    fs_seqs = set()
    fs_edges = 0
    neut_edges_2 = 0
    interior_fs = 0
    endpoint_fs = 0
    violations = 0
    witnesses = []

    for s, idx in native.items():
        deg = 0
        for bit in range(L):
            nb = s ^ (1 << bit)
            if nb in native:
                deg += 1
                if native[nb] == idx:
                    neut_edges_2 += 1
                elif ((s >> bit) & 1) == 0:
                    # Directed P -> H fold-switching edge
                    fs_edges += 1
                    fs_seqs.add(s)
                    fs_seqs.add(nb)
                    c_old = maps[idx][0]
                    c_new = maps[native[nb]][0]
                    e_old_old = native_e[s]
                    e_new_new = native_e[nb]
                    e_old_new = contacts_on_seq(c_new, s)
                    e_new_old = contacts_on_seq(c_old, nb)
                    dk_old = site_h_contacts(c_old, s, bit)
                    dk_new = site_h_contacts(c_new, s, bit)
                    assert e_new_old == e_old_old + dk_old
                    assert e_new_new == e_old_new + dk_new
                    is_end = bit == 0 or bit == L - 1
                    if is_end:
                        endpoint_fs += 1
                        if not (dk_old <= 1 and 2 <= dk_new <= 3 and 1 <= e_new_new - e_old_old <= 2):
                            violations += 1
                        if L == 13:
                            witnesses.append(
                                {
                                    "type": "endpoint",
                                    "pos": bit,
                                    "s_old": seq_str(s, L),
                                    "s_new": seq_str(nb, L),
                                    "e_old": e_old_old,
                                    "e_new": e_new_new,
                                    "dk_old": dk_old,
                                    "dk_new": dk_new,
                                }
                            )
                    else:
                        interior_fs += 1
                        if not (
                            dk_old == 0
                            and dk_new == 2
                            and e_new_new == e_old_old + 1
                            and e_old_new + 1 == e_old_old
                            and e_new_old + 1 == e_new_new
                        ):
                            violations += 1
                        if L == 11:
                            witnesses.append(
                                {
                                    "type": "interior",
                                    "pos": bit,
                                    "s_old": seq_str(s, L),
                                    "s_new": seq_str(nb, L),
                                    "e_old": e_old_old,
                                    "e_new": e_new_new,
                                    "dk_old": dk_old,
                                    "dk_new": dk_new,
                                }
                            )
        if deg == 0:
            iso += 1

    assert violations == 0, f"Selection rule violation at L={L}!"
    return {
        "L": L,
        "saws": total_saws,
        "cmaps": len(maps),
        "U": U,
        "D_str": D_str,
        "iso": iso,
        "fs_seq": len(fs_seqs),
        "fs_edge": fs_edges,
        "neut_edge": neut_edges_2 // 2,
        "interior_fs": interior_fs,
        "endpoint_fs": endpoint_fs,
        "violations": violations,
        "witnesses": witnesses,
        "sec": round(time.time() - t0, 3),
    }


def main():
    Lmax = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    rows = [analyze_length(L) for L in range(4, Lmax + 1)]
    print("L  | SAWs   | U    | D_str | iso | FS_edge | Neut | Int | End | Viol")
    for r in rows:
        print(
            f"{r['L']:2d} | {r['saws']:6d} | {r['U']:4d} | {r['D_str']:5d} | {r['iso']:3d} | "
            f"{r['fs_edge']:7d} | {r['neut_edge']:4d} | {r['interior_fs']:3d} | {r['endpoint_fs']:3d} | {r['violations']:4d}"
        )
    print("U_seq:", [r["U"] for r in rows])
    print("iso_seq:", [r["iso"] for r in rows])
    print("FS_edge_seq:", [r["fs_edge"] for r in rows])
    for r in rows:
        if r["witnesses"]:
            print(f"WITNESSES L={r['L']}:", json.dumps(r["witnesses"]))


if __name__ == "__main__":
    main()
