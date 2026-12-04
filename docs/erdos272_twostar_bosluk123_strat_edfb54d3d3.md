# Erdős #272 — Genel İki-Yıldız Rejiminde `|F| <= C(N,2) + 1`: BOŞLUK 1, 2 ve 3 Kanıt, Çürütme ve `N = 13` / `N = 25` Sertifika Raporu

- **Paket:** `STRAT-EDFB54D3D3` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `taylanyaylan78`
- **Tarih (UTC):** `2026-12-04` | **Maliyet:** `0.0000 USD` (izole sandbox VM 2 vCPU, alp-bulut CPU kullanılmadı)
- **Yeni Doğrulanmış Dosyalar:**
  - `formal/Erdos272TwoStarBosluk3aCollapseAndRefutation.lean` (`hub_sandbox_lean` `exit_code=0`, 0 uyarı, 7 evrensel teorem + 3 sonlu `decide` tanığı)
  - `data/erdos272_twostar_bosluk1_n25_and_n13_cert.json`
  - `tests/test_erdos272_twostar_bosluk3a_strat_edfb.py`

## 1. BOŞLUK 1 (`|C*_{a,b}| = O(N)` / `o(N^2)` — Rejim `T_x != empty, T_y != empty`)

- **(i) İddianın Tam İfadesi:** Sabit `1 <= a < b <= N` ve `D = b - a >= 1` için, her `A in C*_{a,b}` üyesinin `{a, b} subseteq A`, `|A| >= 4`, eğri (AP olmayan) ve her `w in A \ ({a, b} U G(a, b))` öğesinin `{a, b, w}` içeren bir `P subseteq A` AP'si tarafından gerildiği ikili AP-kesişimli aileler için `|C*_{a,b}| <= 2*comp(D) + incomp(D) <= tau(D)*(tau(D) - 1) < 16 * D^(2/3) < 16 * N^(2/3) = o(N)`.
- **(ii) Kullanılan Lemma ve Kaynağı:**
  - Bölen-çifti üst sınırı ve Bézout köprüsü (`Erdos272TwoStarBosluk1DivisorPairClosure.lean`, `STRAT-FBB6C30E83`; `Erdos272TwoStarBosluk1GeneralDAndSecondLossCE.lean`, `KOMUTAN-KURTAR-f24a0ba250`).
  - Yang (2026), *Exact values and exact upper bounds for families of integers with arithmetic progression intersections (Erdos Problem #272)* (`arXiv:2607.23004v1`), Lemma 7.9 ve Önerme 7.4 (Rejim 1 kesin eşik `N >= 470`, analitik `N >= 535`).
- **(iii) Doğrulama Betiği:** Önceki `KOMUTAN-KURTAR-f24a0ba250` teslimindeki `N = 4..18` taraması, bu turda izole sandbox VM'de C++ Tomita max-klik çözücüsü ile tüm simetri çiftleri üzerinde **`N = 25`'e kadar** (7 yeni kesin terim: `N = 19..25`) genişletilmiş ve tüm `N = 19..25` tanıkları Python'da tanımdan bağımsız doğrulanmıştır (`tests/test_erdos272_twostar_bosluk3a_strat_edfb.py`).
- **(iv) Küçük `N` Kaba Kuvvet Karşı-Örnek Taraması (`N = 4..25`):**
  - Kesin `max |C*_{a,b}|` dizisi (`N = 4..25`, 22 terim):
    `0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 5, 6, 6, 6, 8, 8, 8, 8, 8, 8, 10`.
  - Yeni kesin maksimumlar: `N = 19..22` -> `8` (`pair=(7,13), D=6`), `N = 23..24` -> `8` (`pair=(5,17), D=12`), `N = 25` -> `10` (`pair=(7,19), D=12`, 156 simetri çifti, 0.449s).
  - Tüm `N = 4..25` boyunca `|C*_{a,b}| <= 2*comp(D) + incomp(D)` sınırı 0 ihlalle doğrulanmıştır.
  - Yerel OEIS 2026-01 (392,167 dizi) taramasında 0 eşleşme vardır.
- **Durum:** **KAPANDI (EVRENSEL, tüm asal ve bileşik `D >= 1`, `N >= 470` için Rejim 1 kapalı).**

## 2. BOŞLUK 2 (`|F_y| = 1`, `2 <= m < eps_x` Ara Bandı)

- **(i) İddianın Tam İfadesi:** `F_y = {B}` tek öğeli ve `m = N - 1 - |B| >= 1` iken her `N >= 3` için `|F_x U F_xy| <= C(N, 2) - 1`, dolayısıyla `|F| = |F_x U F_xy| + 1 <= C(N, 2) < C(N, 2) + 1`.
- **(ii) Kullanılan Lemma ve Kaynağı:**
  - Kritik-4 Lemması + Dört Sınıflı Birebir Gönderim (`A_claude`, `thm:degree`) + Çift Sayım `|D_+| <= m` + Kesinlik Adımı (`A_dorg5525` §2 Adım 8: `|D_+| = m` eşitliğinde `{-d_max, +d_max} in Q_B \ K_x`).
  - Pure-Init Lean 4.36.0 kanıtları: `Erdos272TwoStarBosluk2SingleAvoider.lean` (`STRAT-1AA362A8D3`), `Erdos272TwoStarBosluk2.lean` (`STRAT-69AE77F028`), `Erdos272TwoStarBosluk2UnifiedBridge.lean` (`STRAT-FBB6C30E83`).
- **(iii) & (iv) Doğrulama ve Karşı-Örnek Taraması:** `N = 3..13` global iki-yıldız sertifikasında (`|F_y| = 1` kapalı olduğundan dal-sınır araması `|F_x| >= 2, |F_y| >= 2` kesmesiyle kesinleşir) 0 karşı-örnek.
- **Durum:** **KAPANDI (EVRENSEL, tüm `N >= 3, m >= 1`).**

## 3. BOŞLUK 3 (`|F_y| >= 2`, `T_y = empty` veya `[N] \ {x} in F_y` iken `m_y >= 3`)

- **(i) İddianın Tam İfadesi:**
  - **3a (`Q = [N] \ {x} in F_y`, `m_y >= 3`):** Önceki `erdos272_twostar_eylem62571_proof_note.md` dosyasında indirgenen hedef eşitsizlik `|F_y| <= 1 + m_y + |Q_{F_y} \ K*_x|`.
  - **3b (`|F_y| >= 2`, `T_y = empty`, `Q not in F_y`):** `|F_y| <= 1 + m_y + |Q_{F_y} \ K*_x| - g_x`.
- **(ii) Bu Turda Kanıtlanan Yeni Evrensel Lemmalar ve Çürütme (`formal/Erdos272TwoStarBosluk3aCollapseAndRefutation.lean`):**
  1. **Bağımsız 3a Eşitsizliğinin Çürütülmesi (YENİ OLUMSUZ BULGU):** `F_x != empty` (yıldızsızlık) koşulu kullanılmadan, yalnızca `Q = [N] \ {x} in F_y` ve `F_y` ikili AP-kesişimliliği varsayımıyla `|F_y| <= 1 + m_y + |Q_{F_y}|` eşitsizliği (`K*_x = empty` olsa bile) **YANLIŞTIR**:
     - `N = 10, x = 1, y = 6`: `[2..10]` içinde `6` içeren `>= 2` öğeli tüm 38 AP'nin ailesi (`Q = [2..10] in F_y`) ikişer ikişer AP-kesişimlidir; `m_y = 8`, `|Q_{F_y}| = 28`, dolayısıyla `|F_y| = 38 > 37 = 1 + 8 + 28` (Lean 4 `decide` ile doğrulandı: `bosluk3a_standalone_refuted_N10_by_decide` ve `bosluk3a_N10_38sets_pairwise_ap_by_decide`).
     - `N = 14, x = 1, y = 8`: `[2..14]` içinde `8` içeren tüm 80 AP'nin ailesi için `m_y = 12`, `|Q_{F_y}| = 66`, dolayısıyla `|F_y| = 80 > 79 = 1 + 12 + 66` (`bosluk3a_standalone_refuted_N14_by_decide`).
  2. **Yıldızsızlık Engeli (`bosluk3a_nonstar_obstruction_card`, evrensel, `decide` yok):** Herhangi bir `A_0 in F_x` (`x in A_0, y not in A_0`) için `|P_y| <= |A_0 \ {x}|` zorunludur. `F_x != empty` eklendiğinde `N = 10` için `max (|F_y| - (1 + m_y + |Q_{F_y}|))` değeri `+1`'den **`-5`**'e (`A_0 = {1,2,5,8}`, `|F_y| <= 32`), `N = 14` için `+1`'den **`-11`**'e (`A_0 = {1,2,6,10,14}`, `|F_y| <= 68`) düşer.
  3. **Küçük `m_y` İçin Evrensel `d = 1` Aralık Çöküşü (`bosluk3a_small_my_forces_d_eq_1`, evrensel, `decide` yok):** `Q = [N] \ {x} in F_y` ve `2 * m_y + 4 <= N` (yani `m_y < floor(N/2) - 1`) ise her `B in F_y \ {Q}` üyesi için ortak fark **`d = 1`** zorunludur (tüm `B in F_y \ {Q}` ardışık aralıklardır).
  4. **İç `x` Bileşen Engeli (`bosluk3a_interior_x_forces_min_missing`, evrensel, `decide` yok):** `2 <= x <= N - 1` iken herhangi bir `d = 1` aralığı `m_B >= min(x - 1, N - x)` sağlar; ayrıca önek-sonek özdeşliği (`bosluk3a_d1_prefix_suffix_surplus`) `(P + 1)*(S + 1) = 1 + (P + S) + P*S` verir.
- **(iii) Lean 4 ve Python Doğrulama:**
  - `hub_sandbox_lean` (`job_id=e272_bosluk3a_collapse_refutation_v2_20261204`): `exit_code=0`, 0 uyarı, 0 `sorryAx`.
  - `tests/test_erdos272_twostar_bosluk3a_strat_edfb.py`: tüm yeni tanıklar ve eşitsizlikler doğrulanır.
- **(iv) Global İki-Yıldız `N = 7..13` Kesin Dal-Sınır Karşı-Örnek Taraması (YENİ REKOR: `N = 13`):**
  - İzole sandbox VM'de bit-paralel BBMC + OpenMP C++ kesin dal-sınır çözücüsü (`k`-çekirdek soyma + `|F_x| >= 2, |F_y| >= 2` Teorem A/BOŞLUK 2 kesmesi):

| `N` | `C(N,2)+1` | Karşı-Örnek Eşiği | Simetri Çifti | Maks. Çekirdek | BBMC Düğümü | Süre (s) | Sonuç |
|---:|---:|---:|---:|---:|---:|---:|---|
| 7 | 22 | >= 23 | 12 | 93 | 501 | 0.001 | **KARŞI-ÖRNEK YOK** |
| 8 | 29 | >= 30 | 16 | 189 | 2,310 | 0.003 | **KARŞI-ÖRNEK YOK** |
| 9 | 37 | >= 38 | 20 | 381 | 11,117 | 0.018 | **KARŞI-ÖRNEK YOK** |
| 10 | 46 | >= 47 | 25 | 765 | 61,821 | 0.158 | **KARŞI-ÖRNEK YOK** |
| 11 | 56 | >= 57 | 30 | 1,533 | 270,202 | 1.294 | **KARŞI-ÖRNEK YOK** |
| 12 | 67 | >= 68 | 36 | 3,069 | 1,124,679 | 11.210 | **KARŞI-ÖRNEK YOK** |
| **13** | **79** | **>= 80** | **42** | **6,141** | **6,168,364** | **132.723** | **KARŞI-ÖRNEK YOK (YENİ)** |

- **Durum (AÇIK KALAN KISIM VE GEREKÇESİ):** **BOŞLUK 3 GENEL `N` İÇİN AÇIKTIR.**
  - **Kapatılamayan Adım:** (a) 3a rejiminde `Q_{F_y} cap K_x != empty` iken `|K_x| - |Z|` artığı ile `|Q_{F_y} cap K_x|` dengesi (özellikle `2 * m_y + 4 > N` büyük `m_y` rejiminde `F_x != empty` zorunluluğunu kantitatif kullanan genel `N` eşitsizliği); (b) 3b rejiminde (`|F_y| >= 2`, `T_y = empty`, `Q not in F_y`) genel `N` ve `m_y >= 3` için `K*_x` birleşimli takas eşitsizliği (`|F_y| + |D_1| <= 1 + m_y + |Q_{F_y} \ K*_x|`).
  - **Gerekçe:** Bu turdaki `N = 10` ve `N = 14` çürütmeleri, `F_y`-tekil bir eşitsizliğin (`F_x != empty` kullanmadan) matematiksel olarak imkânsız olduğunu kanıtlamıştır; genel `N` kapanışı, `F_x` ve `F_y` arasındaki çapraz kesişim kayıplarını eşzamanlı sayan yeni bir iki-taraflı yük-dengeleme (charging) argümanı gerektirmektedir.
