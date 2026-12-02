#!/usr/bin/env python3
"""Hakem v1.1, gorev 4: Tablo 1'i iki jsonl'den kendim uretirim (yinelenen satir, n, e, sonuc, sure);
ayrica denetim.py'nin kurdugu T(m) kenar kumesini kendi T(m) kurulumumla (sinirlar.py) karsilastiririm."""
import json
import os
import sys

R = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", ".."))   # repo root (was an absolute local path)
OUT = R + "/adaylar/s3_e585_ayni_koseli_iki_cevrim/tum_m/out"
sys.path.insert(0, R + "/adaylar/s3_e585_ayni_koseli_iki_cevrim/tum_m")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

rows = {}
for s in ("highs", "cpsat"):
    lines = [json.loads(l) for l in open(f"{OUT}/kontrol_{s}.jsonl") if l.strip()]
    keys = [(r["m"], r["cozucu"], r["kip"], r["kesme"]) for r in lines]
    print(s, "satir:", len(lines), "yinelenen anahtar:", len(keys) - len(set(keys)),
          "kip/kesme:", sorted({(r["kip"], r["kesme"]) for r in lines}), "cozucu alani:", sorted({r["cozucu"] for r in lines}))
    for r in lines:
        rows[(r["m"], s)] = r
cells = [(m, s) for m in range(21, 55, 3) for s in ("highs", "cpsat")]
print("24 hucre mevcut:", all(c in rows for c in cells), " hepsi YOK:", all(rows[c]["sonuc"] == "YOK" for c in cells))
print("n=10m/3+3, e=15m+2:", all(rows[c]["n"] == 10 * c[0] // 3 + 3 and rows[c]["kenar"] == 15 * c[0] + 2 for c in cells))
mine = []
for m in range(21, 55, 3):
    h, c = rows[(m, "highs")], rows[(m, "cpsat")]
    mine.append(f"{m} & {h['n']} & {h['kenar']} & {round(h['sure'])} & {round(c['sure'])} \\\\")
tex = [l.strip() for l in open(R + "/papers/e585/finite_check_table.tex") if "&" in l]
print("benim tablom == finite_check_table.tex:", mine == tex)
for a, b in zip(mine, tex):
    if a != b:
        print("  FARK:", a, "|", b)
print("\n".join(mine))
print("toplam duvar suresi (s): highs", round(sum(rows[(m, 'highs')]['sure'] for m in range(21, 55, 3)), 1),
      "cpsat", round(sum(rows[(m, 'cpsat')]['sure'] for m in range(21, 55, 3)), 1))
print("HiGHS ek (gerekmeyen):", [(m, r["sonuc"]) for (m, s), r in sorted(rows.items()) if s == "highs" and m > 54])

# denetim.tm(m) == benim T(m)?
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    import sinirlar
import denetim
allok = True
for m in range(15, 61, 3):
    n, E, av, bidx = denetim.tm(m)
    V, E2 = sinirlar.T(m)
    # denetim numaralandirmasi: u1=0,u2=1,w=2, a'lar (t ana, j ic), x_0.., y_0..
    name = ['u1', 'u2', 'w'] + [('a', t, j) for t in range(4) for j in range(m // 3)] + \
           [('x', i) for i in range(m)] + [('y', i) for i in range(m)]
    mapped = {frozenset((name[i], name[j])) for i, j in E}
    ok = mapped == E2
    allok &= ok
print("denetim.tm(m) kenar kumesi == bagimsiz T(m), m=15..60:", allok)
