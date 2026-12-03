# Erdos #272 Iki-Yildiz Rejimi — BOSLUK 1, 2, 3 Denetimi, Asal-Fark Kapanisi, hGap3 Curutmesi ve N=11 Sertifikasi

- **Paket:** `STRAT-5D0D4E39B6` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `alchengtang7` | **Tarih:** `2026-12-03` | **Maliyet:** `0.00 USD`
- **Depo Notu:** Gorev isteminde `proofgate` deposu anilsa da iki-yildiz rejimi BOSLUK 1, 2 ve 3 Lean dosyalari `erdos-kucuk-degerler/formal/` altindadir (`Erdos272TwoStarBosluk1Crooked.lean`, `Erdos272TwoStarBosluk2SingleAvoider.lean`, `Erdos272TwoStarBosluk3MultiAvoider.lean`). Bu calisma onceki `STRAT-1AA362A8D3` (PR #48) ve `STRAT-69AE77F028` teslimlerini tekrarlamadan yeni kanit ve karsi-ornekleri ekler.

## 1. BOSLUK Durum Tablosu

| BOSLUK | Mevcut Dosyadaki Gerekce Isareti | Durum | Yeni Kanit / Karsi-Ornek / Tanik |
|---|---|---|---|
| **BOSLUK 1** (`|C*_{a,b}| = O(N)`) | `Erdos272TwoStarBosluk1Crooked.lean`: bilesik `b-a` icin `K` acik hipotez | **KISMI KAPANDI (Asal `D`) / ACIK (Bilesik `D`)** | **Yeni Teorem (Asal Fark Kapanisi):** Her asal `p = b - a` icin `|C*_{a,b}| <= 2` (evrensel, keskin: `A_L=[a,b]U{a-p}`, `A_R=[a,b]U{b+p}`). `N=4..14` tam C++ max-klik dizisi `[0,1,1,2,2,2,2,3,3,4,4]` (`N=13,14` yeni: `|C*_{1,7}|=4`). Bilesik `D` icin `O(1)` curutme taniklari: `D=6` (`N=19->8`), `D=12` (`N=37->14`), `D=30` (`N=91->24`). |
| **BOSLUK 2** (`|F_y|=1`, `2 <= m < eps_x`) | `Erdos272TwoStarBosluk2SingleAvoider.lean` (`STRAT-1AA362A8D3`) & `Erdos272TwoStarBosluk2.lean` (`STRAT-69AE77F028`) | **KAPANDI** | Tum `N >= 3, m >= 1` icin `|F| <= C(N,2) < C(N,2)+1`. `strictness_tight_max_pair` + `sym_pair_not_bad` (`{-d_max, +d_max} not in K_x`) koprusu bagimsiz dogrulandi. |
| **BOSLUK 3** (`|F_y| >= 2`, `hGap3`) | `Erdos272TwoStarBosluk3MultiAvoider.lean`: `hGap3 : |F_y| + |D_1| <= 1 + m_y + |Q_{F_y} \\ K_x|` | **hGap3 CURUTULDU / Global Genel N ACIK** | **Yeni Karsi-Ornekler:** `hGap3` bagimsiz bir lemma olarak **YANLISTIR** — `N=6, (1,3)` (`|F_y|=6 > 4`), `N=7, (1,3), T_y=bos` (`|F_y|=6 > 5`) ve `N=8, (1,5), T_y=bos` (`|F_y|=12 > 8`). Kok neden: `hZ : |Z| <= |K_x| + |D_1|` esitsizligi `|K_x| - |Z|` artigini (`N=6`'da `8-1=7`) atar; kapanis icin `|K_x U Q_{F_y}| - |Z|` birlesik artigi (`K*_x`) zorunludur. Global `|F| <= C(N,2)+1` icin C++ tam dal-sinir taramasi **`N=11`** (30 simetri cifti, 269,906 dugum, 2.93s, `INFEASIBLE`) degerine genisletildi. |

## 2. BOSLUK 1 — Asal Fark (`b - a = p` Asal) Icin `|C*_{a,b}| <= 2` Kaniti

1. **Cekirdek Kapsamasi (`[a, b] subseteq A`):** `b - a = p` asal ise `p`'nin bolenleri yalniz `1` ve `p`'dir. Her `A in C*_{a,b}` egri oldugundan `a + pZ` disinda en az bir `u in A` icerir. `p > 2` ise `G(a,b) = {a-p, b+p} subseteq a + pZ` oldugundan `u not in G(a,b)` ve `u` zorunlu olarak `delta = 1` ile gerilir (`[a,b] subseteq A`). `p = 2` ise `u = a+1` veya `delta = 1` gerilmesi yine `[a,b] subseteq A` verir.
2. **Sol/Sag Dis Nokta Ayrisimi:** `[L_A, R_A]`, `A` icinde `[a, b]`'yi iceren maksimal 1-adimli aralik olsun (`L_A - 1 not in A`, `R_A + 1 not in A`). `A` egri oldugundan `A != [L_A, R_A]`, yani `A` ya bir sol dis noktaya (`a - m_A p < L_A`, `m_A >= 1`) ya da bir sag dis noktaya (`b + r_A p > R_A`, `r_A >= 1`) sahiptir.
3. **Cakisma Celiskisi (En Cok 1 Sol, En Cok 1 Sag):** Iki farkli `A, B in C*_{a,b}` ikisi de sol dis noktaya sahipse `m = min(m_A, m_B) >= 1` icin `z = a - m p in A cap B` olur (`A` ve `B` icindeki `p`-adimli gerilmeden). `m = m_A` ise `z < L_A - 1 < a` ve `L_A - 1 not in A cap B`; `m = m_B` ise `z < L_B - 1 < a` ve `L_B - 1 not in A cap B`. Oysa `{a, a+1} subseteq [a, b] subseteq A cap B` oldugundan `A cap B` ardisik iki oge ile bir ic delik icerir ve AP olamaz. Simetrik olarak en cok 1 sag dis noktali uye vardir. Dolayisiyla **`|C*_{a,b}| <= 2`**.

## 3. Dogrulama Komutu

```bash
python3 -m unittest -v tests/test_erdos272_twostar_bosluk123_strat5d0d.py
```
