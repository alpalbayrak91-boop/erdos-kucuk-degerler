#!/usr/bin/env python3
"""Bagimsiz hakem: gadget-ayrisimi + tam pencere (Minkowski) hesabi.

Bir bolumleme (ardisik bloklar) onerilir ve GRAFIN KENDISINDEN dogrulanir:
  - her blok bagli, tam 3 dis kenar, 3 farkli baglanti kosesi;
  - bolum grafi basit ve kubik.
Garcia'nin Pencere Lemmasi (her dongu ya bir blok icinde ya da bolum grafinin bir dongusunun
kaldirmasi; uzunluk = l + sum s_i, s_i blok-ici basit yol uzunlugu) ile TUM dongu uzunluklari
tam hesaplanir. Yol kumeleri blok alt grafindan dogrudan sayilir (sablon varsayimi yok).
"""
import sys, json, os
from collections import Counter
import networkx as nx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g6 import read_g6

FORBID = [4, 8, 16, 32, 64]


def garcia_h7():
    # Garcia (arXiv:2609.04686, Bolum 3): u,v,w baglanti; a,b,c,d ic; kenarlar va,ab,bw,cv,wd,ac,cu,ud,db
    G = nx.Graph()
    E = [('v', 'a'), ('a', 'b'), ('b', 'w'), ('c', 'v'), ('w', 'd'), ('a', 'c'), ('c', 'u'), ('u', 'd'), ('d', 'b')]
    G.add_edges_from(E)
    return G


def garcia_h15():
    G = nx.Graph()
    for X in 'AB':
        for (p, q) in garcia_h7().edges():
            G.add_edge(p + X, q + X)
    G.add_edge('vA', 'vB'); G.add_edge('wA', 'z'); G.add_edge('z', 'wB')
    return G  # baglantilar: u=z, v=uB, w=uA


H7, H15 = garcia_h7(), garcia_h15()
H7_ATT = {'u': 'u', 'v': 'v', 'w': 'w'}
H15_ATT = {'u': 'z', 'v': 'uB', 'w': 'uA'}


def simple_paths_lengths(H, p, q):
    """p-q basit yol uzunluklari icin Counter (uzunluk -> yol sayisi)."""
    if p == q:
        return Counter({0: 1})
    cnt = Counter()
    vis = {p}
    def dfs(u, d):
        for v in H[u]:
            if v == q:
                cnt[d + 1] += 1
            elif v not in vis:
                vis.add(v); dfs(v, d + 1); vis.discard(v)
    dfs(p, 0)
    return cnt


def internal_cycles(H):
    cnt = Counter()
    nodes = sorted(H.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    for s in nodes:
        path = [s]; vis = {s}
        def dfs(u):
            for v in H[u]:
                if idx[v] < idx[s]:
                    continue
                if v == s:
                    if len(path) >= 3 and idx[path[1]] < idx[path[-1]]:
                        cnt[len(path)] += 1
                elif v not in vis:
                    vis.add(v); path.append(v); dfs(v); path.pop(); vis.discard(v)
        dfs(s)
    return cnt


def analyse(g6path, sizes, cyc_file=None, base_g6=None, Tcount=None, label=''):
    n, adj, _ = read_g6(g6path)
    assert sum(sizes) == n, (sum(sizes), n)
    nb = len(sizes)
    block_of = [0] * n
    off = 0
    starts = []
    for b, sz in enumerate(sizes):
        starts.append(off)
        for v in range(off, off + sz):
            block_of[v] = b
        off += sz
    # dis kenarlar ve baglantilar
    att = {}          # (b, nbblock) -> baglanti kosesi (b icinde)
    ext_cnt = Counter()
    qadj = [set() for _ in range(nb)]
    multi = False
    for v in range(n):
        for w in adj[v]:
            bv, bw = block_of[v], block_of[w]
            if bv != bw:
                ext_cnt[bv] += 1
                if (bv, bw) in att:
                    multi = True
                att[(bv, bw)] = v
                qadj[bv].add(bw)
    ok = True
    problems = []
    if multi:
        ok = False; problems.append('coklu kenar (bolum grafi basit degil)')
    for b in range(nb):
        if ext_cnt[b] != 3 or len(qadj[b]) != 3:
            ok = False; problems.append(f'blok {b}: dis kenar {ext_cnt[b]}, komsu blok {len(qadj[b])}')
            break
    # blok alt graflari, tip tanima, yol kumeleri
    blocks = []
    types = Counter()
    min_path = 10 ** 9
    intcyc_total = Counter()
    pathsets = {}   # (b, a1, a2) -> Counter
    utype_ok = True
    for b in range(nb):
        vs = range(starts[b], starts[b] + sizes[b])
        H = nx.Graph()
        H.add_nodes_from(vs)
        for v in vs:
            for w in adj[v]:
                if block_of[w] == b:
                    H.add_edge(v, w)
        if not nx.is_connected(H):
            ok = False; problems.append(f'blok {b} bagli degil'); break
        atts = [att[(b, c)] for c in sorted(qadj[b])]
        if len(set(atts)) != 3:
            ok = False; problems.append(f'blok {b}: baglanti koseleri farkli degil'); break
        # tip: Garcia H7/H15 ile baglanti-korumali izomorfizm, u'yu bul
        tmpl, tatt = (H7, H7_ATT) if sizes[b] == 7 else (H15, H15_ATT) if sizes[b] == 15 else (None, None)
        utag = None
        if tmpl is not None:
            GM = nx.algorithms.isomorphism.GraphMatcher(H, tmpl)
            for m in GM.isomorphisms_iter():
                imgs = {m[a] for a in atts}
                if imgs == set(tatt.values()):
                    inv = {m[a]: a for a in atts}
                    utag = inv[tatt['u']]
                    break
        if utag is None:
            utype_ok = False
            types['bilinmeyen'] += 1
        else:
            types['H7' if sizes[b] == 7 else 'H15'] += 1
        ic = internal_cycles(H)
        intcyc_total.update(ic)
        for i in range(3):
            for j in range(3):
                if i != j:
                    c = simple_paths_lengths(H, atts[i], atts[j])
                    pathsets[(b, atts[i], atts[j])] = c
                    min_path = min(min_path, min(c))
        blocks.append(dict(atts=atts, u=utag, nbrs=sorted(qadj[b])))
    res = dict(label=label, n=n, blocks=nb, partition_valid=ok, problems=problems[:3], types=dict(types),
               all_blocks_match_garcia=utype_ok, min_internal_traversal=min_path,
               internal_cycle_lengths=sorted(intcyc_total), internal_forbidden=[L for L in FORBID if intcyc_total.get(L)])
    if not ok:
        return res, None
    # bolum grafi ve taban grafi karsilastirmasi
    Q = nx.Graph()
    for b in range(nb):
        for c in qadj[b]:
            Q.add_edge(b, c)
    res['quotient_cubic'] = all(Q.degree(b) == 3 for b in range(nb))
    if base_g6:
        bn, badj, _ = read_g6(base_g6)
        B = nx.Graph()
        for v in range(bn):
            for w in badj[v]:
                B.add_edge(v, w)
        res['quotient_equals_base_identity'] = (set(map(frozenset, Q.edges())) == set(map(frozenset, B.edges())))
        if not res['quotient_equals_base_identity']:
            res['quotient_iso_base'] = nx.is_isomorphic(Q, B)
    # H7 kumesinin bagimsizligi
    I = [b for b in range(nb) if sizes[b] == 7]
    Iset = set(I)
    res['H7_count'] = len(I)
    res['H7_edges_inside_I'] = sum(1 for b in I for c in qadj[b] if c in Iset) // 2
    # taban donguleri
    cycles = []
    with open(cyc_file) as f:
        for line in f:
            p = list(map(int, line.split()))
            cycles.append(p[1:])
    Ls = Counter(len(c) for c in cycles)
    res['base_cycle_counts'] = dict(sorted(Ls.items()))
    Lmax_enum = max(Ls)
    # tam pencere hesabi
    TMAX = 70
    capmask = (1 << (TMAX + 1)) - 1
    hits = Counter()
    lmin_hist = Counter()
    global_min_lift = 10 ** 9
    bad_examples = []
    count_poly = Counter()
    for cyc in cycles:
        l = len(cyc)
        mask = 1 << l
        lmin = l
        poly = {l: 1} if Tcount else None
        for i in range(l):
            x, y, z = cyc[i], cyc[i - 1], cyc[(i + 1) % l]
            a1, a2 = att[(x, y)], att[(x, z)]
            ps = pathsets[(x, a1, a2)]
            lmin += min(ps)
            nm = 0
            for s in ps:
                nm |= (mask << s)
            mask = nm & capmask
            if Tcount:
                np_ = Counter()
                for e1, c1 in poly.items():
                    for s, c2 in ps.items():
                        if e1 + s <= Tcount:
                            np_[e1 + s] += c1 * c2
                poly = np_
        lmin_hist[lmin] += 1
        global_min_lift = min(global_min_lift, lmin)
        for T in FORBID:
            if (mask >> T) & 1:
                hits[T] += 1
                if len(bad_examples) < 3:
                    bad_examples.append((T, cyc))
        if Tcount:
            for e, c in poly.items():
                count_poly[e] += c
    res['forbidden_hits_from_base_cycles'] = dict(hits)
    res['bad_examples'] = bad_examples
    res['min_lift_over_enumerated_cycles'] = global_min_lift
    res['lmin_histogram_low'] = dict(sorted(lmin_hist.items())[:8])
    res['tail_bound'] = f'l >= {Lmax_enum + 1} icin uzunluk >= (1+{min_path})*{Lmax_enum + 1} = {(1 + min_path) * (Lmax_enum + 1)}'
    if Tcount:
        tot = Counter(count_poly)
        for L, c in intcyc_total.items():
            tot[L] += c
        res['predicted_counts'] = {T: tot.get(T, 0) for T in range(3, Tcount + 1)}
    return res, blocks


if __name__ == '__main__':
    pass
