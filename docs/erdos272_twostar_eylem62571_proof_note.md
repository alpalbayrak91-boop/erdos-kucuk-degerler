# Erdos 272 (EYLEM-62571) — Genel Iki-Yildiz Rejiminde |F| <= C(N,2) + 1 Kanit Guncellemesi ve BOSLUK 1-3 Durum Raporu

- **Gorev / Paket:** `EYLEM-62571` | `STRAT-69AE77F028` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` (`mahokardas1@gmail.com`)
- **Tarih (UTC):** `2026-12-03` | **Maliyet:** `0.0000 USD`
- **Dayanak Dosyalar:** `e272/teslim/D_hortazork_20261203-1025.md`, `e272/teslim/A_claude_20261203-1318.md`, `e272/teslim/A_dorg5525_20261203-1042.md`, `e272/hakem_triyaj/TRIYAJ_20261203.md`
- **Yeni Artefaktlar:**
  - `erdos-kucuk-degerler/formal/Erdos272TwoStarBosluk2.lean`
  - `erdos-kucuk-degerler/data/erdos272_twostar_n7_10_no_counterexample.json`
  - `erdos-kucuk-degerler/tests/test_erdos272_twostar_eylem62571.py`
  - `e272/teslim/D_mahokardas1_EYLEM62571_20261203.md`

## 1. Mevcut Dosyadaki BOSLUK 1, 2, 3 Listesi, Gerekceleri ve Eksik Lemma Numaralari

Kaynak: `e272/teslim/D_hortazork_20261203-1025.md` (Bolum 0 ve Bolum 4). `F`, `[N]` uzerinde `{x, y} in F` iceren yildizsiz AP-kesisimli bir aile ve `F = F_xy + F_x + F_y` (`F_x != empty`, `F_y != empty`) olsun.

| BOSLUK | Mevcut Dosyadaki Konumu | Eksik Lemma / Teorem | Gerekce (Neden Acik Isaretlendi) | Guncel Durum |
|---|---|---|---|---|
| **BOSLUK 1** | Bolum 4 / Adim 3.3 | **Lemma D5** (`|C^*_{a,b}| = O(N)` veya `o(N^2)`) | `T_x != empty, T_y != empty` rejiminde tum egri uyeler 5 adet iki-noktali yildiza indirgenir; ancak her ogesi gerilmis egri uyeler (`C^*_{a,b}`) birden fazla bolen dogrusunun araliklarini birlestirebildiginden genel `O(N)` sayimi kanitlanamamistir. | **ACIK** (N <= 6 brute-force + N <= 10 tam dogrulama tamamlandi; genel N kaniti acik) |
| **BOSLUK 2** | Bolum 4 / Adim 2.2 | **Sonuc D2a ara bandi** (`|F_y| = 1`, `2 <= m < eps_x`) / **Teorem A (`thm:degree`) + Kesinlik Lemmasi** | `m = 2` icin `l, r >= 2` AP uyeleri hayatta kalabildiginden (`{-3..3} \ {0,-2,2} = {-3,-1,1,3}`) `eps_x = 0` tek basina dogru degildir; `eps_x - m - |Q_B \ K_x| <= 0` dengesi gerekiyordu. | **KAPANDI** (Teorem A + `A_dorg5525` Bolum 2 Adim 8 Kesinlik Lemmasi ile tum `N >= 3, m >= 1` icin `|F| <= C(N,2) < C(N,2)+1`; Lean 4 taslagi `Erdos272TwoStarBosluk2.lean` yazildi) |
| **BOSLUK 3** | Bolum 4 / Adim 2.3 | **Teorem D3 genellemesi** (`m_y >= 3`) ve **Coklu-Kacinici Takas Lemmasi (Hedef B / T-K*)** | `|F_y| >= 2` ve `T_y = empty` (veya `[N]\{x} in F_y`, `m_y >= 3`) rejiminde `|F_y| - m_y - |Q_{F_y} \ K_x| + eps_x <= 1` esitsizligi; `N = 8` satir 260 ve `N = 10` (boy 45) karsi-ornekleri naif coklu-kacinici esitsizligini curutmus, `K*` iyilestirmesi (`T-K*`) yalniz sanisal (conjecture) duzeydedir. | **ACIK** (Yang 2026 indirgeme zinciri cikarildi; `N <= 10` karsi-ornek yok kanitlandi; genel `N` ve `m_y >= 3` kaniti acik) |

## 2. BOSLUK 1 — Kucuk N (`N <= 6`) Brute-Force Dogrulama Defteri

`test_erdos272_twostar_eylem62571.py` ve `run_e272_bosluk1_and_cpsat.py` ile `3 <= N <= 6` araligindaki tum `{a, b}` ciftleri (`3 + 6 + 10 + 15 = 34` cift) ve `{a, b}` iceren tum `|A| >= 4` egri altkumeleri uzerinde kesin azami klik hesabi yapilmistir:

| N | Taranan `{a,b}` Cifti | `max |C_{a,b}|` | `N - 3` | `max |C^*_{a,b}|` | En Buyuk `C^*_{a,b}` Tanigi |
|---|---|---|---|---|---|
| 3 | 3 | 0 | 0 | 0 | yok |
| 4 | 6 | 0 | 1 | 0 | yok |
| 5 | 10 | 2 | 2 | 1 | `{a,b}={1,3}`, `A={1,2,3,5}` |
| 6 | 15 | 3 | 3 | 1 | `{a,b}={1,3}`, `A={1,2,3,5}` |

Sonuc: `N <= 6` icin `max |C_{a,b}| <= N - 3` ve `max |C^*_{a,b}| <= 1` kesin olarak dogrulanmistir.

## 3. BOSLUK 2 — Tum `N >= 3` Icin Kapanis Kaniti ve Lean 4 Taslagi

### 3.1 Matematiksel Kapanis (`|F_y| = 1`, `m = N - 1 - |B| >= 1`)
`F_y = {B}` tek uyeli oldugunda `F = (F_x U F_xy) U {B}` ayrismasinda `G = F_x U F_xy` ailesinin her uyesi `x`'i icerir ve `B != [N] \ {x}` (`m >= 1`) kumesiyle bos olmayan bir AP'de kesisir:
1. **Kritik-4 Lemmasi (`A_claude` Adim 4 / `A_dorg5525` §2 Adim 3):** Goreli koordinatlarda (`x = 0`), `M = ([N]\{x}) \ B`, `|M| = m` ve `M_tilde_d = {u/d : u in M, d | u}` olsun. `|M_tilde_d cap {-2,-1,1,2}| <= 1` ise `S_d` icindeki her AP uyesi `min(l, r) <= 1` saglar.
2. **Dort Sinifli Birebir Gonderim (`A_claude` Lemma `lem:onesided`):** `min(l, r) <= 1` saglayan her `d` dogrusunda `phiOneSided` birebirdir, goruntuleri `d`-ilkel ve kotu ciftlerdir; dolayisiyla `|S_d| <= P_d` (`eps_d = 0`).
3. **Iki Parcali Cizgede Cift Sayim (`|D_+| <= m`):** `D_+ = {d >= 1 : |M cap {-2d,-d,d,2d}| >= 2}` kumesinde her `d in D_+` icin `deg(d) >= 2`, her `u in M` icin `deg(u) <= 2` (`d in {|u|, |u|/2}`). Dolayisiyla `2|D_+| <= 2m => |D_+| <= m`.
4. **Kesinlik Adimi (`A_dorg5525` §2 Adim 8, `TRIYAJ_20261203.md` hakem onayli):** `|D_+| <= m - 1` ise dogrudan `|G| <= C(N,2) - 1`. Eger `|D_+| = m >= 1` ise cift sayimda esitlik zorunludur; `d_max = max(D_+)` icin `+-2*d_max not in M` (aksi halde `2*d_max in D_+`), dolayisiyla `{-d_max, +d_max} subseteq M` olur. Bu cift `Q_B` icindedir ve `{-d_max, 0, +d_max}` bir AP oldugundan kotu cift degildir (`not in K(Z)`). Boylece `|Q_B \ K(Z)| >= 1` ve `|G| <= C(N,2) - 1`.
5. **Kapanis:** `|F| = |G| + 1 <= (C(N,2) - 1) + 1 = C(N,2) < C(N,2) + 1` — **BOSLUK 2 tum `N >= 3` ve tum `2 <= m < eps_x` ara bandi icin tamamen kapanmistir.**

### 3.2 Lean 4 Taslagi (`erdos-kucuk-degerler/formal/Erdos272TwoStarBosluk2.lean`)
Dosyada `sorry` olmadan `pure-Init` ile su teoremler formal olarak yazilmistir:
- `critical4_empty`, `critical4_remove_pos1`, `critical4_remove_neg1`, `critical4_remove_pos2`, `critical4_remove_neg2`
- `phiInv_left`, `phiOneSided_injective`, `phiOneSided_bad`, `phiOneSided_coprime`
- `double_count_eq`, `listSum_ge_mul`, `listSum_le_mul`, `active_lines_le_missing` (keyfi sonlu listeler uzerinde tumevarimli cift sayim: `|D| <= |M|`)
- `inWindow_pos_cases`, `sym_pair_not_bad`, `bosluk2_single_avoider_strict_bound`
*(Not: Yang Lemma 3.3, Lemma 5.1 ve Teorem 5.2 kume-teorik aksiyomlar olarak kagit kanitinda kullanilmistir.)*

## 4. BOSLUK 3 — Literaturdeki Iki-Yildiz Teoreminden Indirgeme Zinciri

Zhanfu Yang (2026), *Exact values and exact upper bounds for families of integers with arithmetic progression intersections (Erdos Problem #272)* (`arXiv:2607.23004v1`) ve mevcut depo kanitlarindan cikarilan tam indirgeme zinciri:

1. **Yang Lemma 7.8** (`|A| >= 2` her `A in F` icin; yildizsiz ailede tek-ogeli uye yoktur).
2. **Yang Onerme 7.10** (`{x, y} in F` => `F = F_xy + F_x + F_y`, `F_x != empty`, `F_y != empty`).
3. **Yang Onerme 3.1 + Teorem 5.3 + Lemma 3.3 + Lemma 5.1 + Teorem 5.2** (`x` merkezli yildizli alt-aile `G = F_x U F_xy` icin `|G| <= C(N,2) - m_y - |Q_{F_y} \ K_x| + g_x`, burada `g_x <= eps_x = floor(min(x-1, N-x)/2)`).
4. **Teorem A (`A_claude` thm:degree) + Kesinlik (`A_dorg5525` §2 Adim 8):** `|F_y| = 1` durumu (BOSLUK 2) tamamen kapanir (`|F| <= C(N,2)+1`).
5. **Teorem D3 (`D_hortazork` Adim 2.3, hakem onayli):** `[N]\{x} in F_y` ve `m_y <= 2` durumu tamamen kapanir (`|F| <= C(N,2)+1`).
6. **Yang Lemma 7.9 + Onerme 7.4 (Teorem D4):** `T_x != empty, T_y != empty` iken `|F_{<=3}| <= 3N - 2`; tum `>=4`-ogeli uyeler AP ise `N >= 349` icin kapanir.
7. **Indirgenmis Acik Cekirdek (BOSLUK 3):** Yukaridaki adimlardan sonra `|F| <= C(N,2) + 1` sinirinin genel kaniti tam olarak su iki acik esitsizlige indirgenir:
   - **3a (`[N]\{x} in F_y`, `m_y >= 3`):** `|F_y| <= 1 + m_y + |Q_{F_y} \ K^*_x|` (`g_x = 0` oldugundan).
   - **3b (`|F_y| >= 2`, `T_y = empty`, `[N]\{x} not in F_y`):** `|F_y| <= 1 + m_y + |Q_{F_y} \ K^*_x| - g_x` (Hedef B `T-K*` esitsizliginin `x` merkezindeki ozel durumu; `TRIYAJ_20261203.md` Q2'de belirtildigi uzere `N <= 10` verisinde azami dereceli `z`'de `0` ihlal ile test edilmis ancak genel `N` icin henuz kanitlanmamistir).

## 5. `N = 7..10` Araliginda CP-SAT ve Bagimsiz Tam Dal-Sinir Karsi-Ornek Taramasi

`erdos-kucuk-degerler/data/erdos272_twostar_n7_10_no_counterexample.json` sertifikasina kaydedilen kesin tarama sonuclari (`|F| >= C(N,2) + 2` aramasi):

| N | `C(N,2)+1` | Karsi-Ornek Esigi | Simetri Cifti | OR-Tools CP-SAT `INFEASIBLE` | C++ Tam Dal-Sinir `INFEASIBLE` | Toplam Dugum (C++) | Sonuc |
|---|---|---|---|---|---|---|---|
| 7 | 22 | >= 23 | 12 | 12 / 12 (`1.46s`) | 12 / 12 (`0.0009s`) | 631 | **KARSI-ORNEK YOK** |
| 8 | 29 | >= 30 | 16 | 16 / 16 (`3.51s`) | 16 / 16 (`0.0047s`) | 1,988 | **KARSI-ORNEK YOK** |
| 9 | 37 | >= 38 | 20 | 20 / 20 (`41.69s`) | 20 / 20 (`0.0229s`) | 5,999 | **KARSI-ORNEK YOK** |
| 10 | 46 | >= 47 | 25 | 23 / 25 (`17` taban + `6` Teorem-A kesmeli) | 25 / 25 (`0.1179s`) | 16,806 | **KARSI-ORNEK YOK** |

Toplam **73 / 73** simetri cifti uzerinde `N = 7..10` araliginda `|F| >= C(N,2) + 2` saglayan hicbir yildizsiz iki-yildiz ailesi **yoktur**.
