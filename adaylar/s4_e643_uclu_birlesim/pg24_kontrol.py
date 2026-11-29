#!/usr/bin/env python3
"""Structure check of the n = 20 and n = 21 witnesses (tanik/pg24_*.txt).

Reads one family per file ("n: a b c; ..."), finds every 5-set and every 4-set whose triples all lie
in the family, and reports: the maximal blocks found, whether the blocks pairwise meet in at most one
point, whether the blocks cover every triple of the family exactly once, and whether every pair of
points lies in exactly one block (for n = 21 this is the design 2-(21,5,1) = PG(2,4)).
Usage: python3 pg24_kontrol.py tanik/pg24_n21_t210.txt tanik/pg24_n20_t180.txt
"""
import sys
from itertools import combinations


def read(path):
    for line in open(path):
        line = line.strip()
        if line and not line.startswith("#"):
            n, _, body = line.partition(":")
            fam = {tuple(sorted(map(int, p.split()))) for p in body.split(";") if p.strip()}
            return int(n), fam


for path in sys.argv[1:]:
    n, fam = read(path)
    five = [S for S in combinations(range(n), 5) if all(t in fam for t in combinations(S, 3))]
    blocks = list(five)
    for S in combinations(range(n), 4):
        if all(t in fam for t in combinations(S, 3)) and not any(set(S) <= set(B) for B in five):
            blocks.append(S)
    inter_ok = all(len(set(A) & set(B)) <= 1 for A, B in combinations(blocks, 2))
    cover = {}
    for B in blocks:
        for t in combinations(B, 3):
            cover[t] = cover.get(t, 0) + 1
    exact = set(cover) == fam and all(v == 1 for v in cover.values())
    pairs = {}
    for B in blocks:
        for p in combinations(B, 2):
            pairs[p] = pairs.get(p, 0) + 1
    all_pairs = all(pairs.get(p, 0) == 1 for p in combinations(range(n), 2))
    sizes = sorted({len(B) for B in blocks})
    print(f"{path}: n={n} triples={len(fam)} blocks={len(blocks)} sizes={sizes} "
          f"pairwise_meet_le_1={int(inter_ok)} triples_covered_exactly_once={int(exact)} "
          f"every_pair_in_exactly_one_block={int(all_pairs)}")
