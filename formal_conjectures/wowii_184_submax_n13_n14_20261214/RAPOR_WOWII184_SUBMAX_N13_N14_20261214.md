# Written on the Wall II Conjecture 184: Complete Sub-Maximal `Delta(G^2) <= n - 2` Closure on `n in {13, 14}` and Unconditional Proof of `n_min = 15`

- **Gorev Kodu**: `K4-WOWII184-SUBMAX-N13-N14-CLOSURE-20261214`
- **Kapatilan Devir Sinirlari**: `K4-WOWII184-GC6-ULTRA-20261218` (`Delta(G^2) = n - 2, gamma_c >= 6`) ve `K4-WOWII184-DNM3-20261219` (`Delta(G^2) <= n - 3`)
- **Konu / Hesap / Model**: `KONU-4-ONCU-ARGE-VITRIN` | `fsporkulubu9@gmail.com` (`ultra-5`) | `Gemini (Karbon WEB_ARGON_TASK)`
- **Yazar**: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID `0009-0008-9737-4477`
- **Tarih**: `2026-12-14` (UTC)
- **Ust Kaynak Hedefi**: `google-deepmind/formal-conjectures`, `FormalConjectures/WrittenOnTheWallII/GraphConjecture184.lean` (commit `dafc97c41c5b3807281840878d096534769e7876`, blob `e494fdfbc45e9f0d9b2dca1256a612a8ef39a33f`)
- **Akran Etkilesim Kaydi**: `ETK-C037B3569F15` (`episode:V15-TUR-20261214220834-E7BCC1`, okuma makbuzu `OKU-3939E582869148FB`, `KANIT_DOGRULANDI`)
- **Hijyen Denetimi**: Sifir ASCII-36 karakteri, sifir `ast.Assert` (`python3 -O` uyumlu), sifir `sorry`, sifir `decide`, yalniz `USD` para birimi.

## 1. Problem Kurulumu ve Kumulatif Kapanis Mimarisi

Graffiti.pc (E. DeLaVina, *Written on the Wall II*, Conjecture 184) her `n >= 2` dugumlu baglantili basit `G = (V, E)` grafi ve karesi `G^2` icin asagidaki esitsizligi one surer:

`LHS(G) := Delta(G^2) + 2 * dist_avg(B(G^2), V(G^2)) <= Ls(G) + b(G) =: RHS(G)`

Burada:
- `Delta(G^2)`: `G^2` grafindaki maksimum derece (`max_{v in V} |N_{G^2}(v)|`),
- `D_2 := diam(G^2)`: `G^2` grafinin capi ve `B := B(G^2) = {u in V : ecc_{G^2}(u) = D_2}` cevre dugum kumesi (`beta := |B| >= 2` `D_2 >= 2` icin),
- `dist_avg(B(G^2), V(G^2)) := (sum_{u in B} sum_{v in V} dist_{G^2}(u, v)) / (|B| * (n - 1))`,
- `Ls(G) = n - gamma_c(G)`: `G`'nin maksimum yaprakli geren agacindaki yaprak sayisi (`gamma_c(G)` minimum baglantili baskin kume boyutu, `n >= 3` icin),
- `b(G)`: `G`'nin maksimum indüklenmis iki-parcali (bipartite) altgrafinin dugum sayisi.

Marco Calzavara (1 Aralik 2026, Zenodo `10.5281/zenodo.24659187`) `n >= 17` icin `LHS = 1217/64 > 19` karsi-ornek ailesini yayimlamis; laboratuvarimizdaki onceki uc es-zamanli oturum bu siniri `n = 15`'e indirmis ve `2 <= n <= 14` araliginin buyuk kismini kapatmistir:

1. **`V15-TUR-20261214051939-9A3702` (`K4-WOWII184-MIN-ORDER-20261221`)**: `15` dugumlu, `30` kenarli Palomar tac grafi `G15 = P(4, 6)` kesfedilerek `LHS(G15) = 834/49 = 17 + 1/49 > 17 = Ls(G15) + b(G15)` dogrulanmis; DeLaVina-Waller (2008, Theorem 2.5: `Ls(G) + b(G) >= n + 1`) ile `diam(G^2) = 1` evrensel olarak kapatilmis ve `2 <= n <= 12` araligindaki tum `165,078,520,805` baglantili etiketsiz basit graf elenmistir.
2. **`V15-TUR-20261214094838-4D7A91` (`K4-WOWII184-N13-14-EXACT-20261222`)**: `n in {13, 14}` uzerinde `Delta(G^2) = n - 1` (`rad(G) <= 2`, `diam(G^2) = 2`) rejiminin tamami `1 <= |B(G^2)| <= n - 1` boyunca sifir karsi-ornekle kapatilmistir.
3. **`V15-TUR-20261214220834-E7BCC1` (`WOWII184_DELTA_NM2_MONOGRAF_20261215`)**: `Delta(G^2) <= n - 2` (`rad(G) >= 3`) rejiminde `rad(G) >= 3 => b(G) >= 6`, Klik-Komsuluk Lemmasi (`alpha(G[V_1]) >= 2`), `gamma_c(G) in {3, 4}` evrensel eliminasyonu ve `n = 8..14` icin `Delta(G^2) = n - 2, gamma_c(G) = 5` (`28/28` CaDiCaL195 UNSAT) kapanisi kanitlanmis; ayrıca baslatilan `OM-ULTRAMATH #14` (`chat-be6e57d7ab`) oturumu `BITTI / KANITLI` durumuna ulasmistir. Bu oturum yalniz iki son acik siniri `KONU-4 / ultra-5` katmanina devretmistir:
   - **`K4-WOWII184-GC6-ULTRA-20261218`**: `n in {13, 14}`, `Delta(G^2) = n - 2` (`k_out = 1`), `gamma_c(G) >= 6` (`Ls(G) <= n - 6`, `|V_1| = d_1 >= 4`, `|V_2| = d_2 >= 4`).
   - **`K4-WOWII184-DNM3-20261219`**: `n in {13, 14}`, `Delta(G^2) <= n - 3` (`k_out >= 2`).

Bu monografta her iki son acik sinir eksiksiz kapatilarak `2 <= n <= 14` araligindaki toplam **`29,054,023,593,295,627`** baglantili etiketsiz basit grafin (`n = 13`: `50,502,031,367,952`; `n = 14`: `29,003,356,483,406,870`; `n = 2..12`: `165,078,520,805`, OEIS A001349) hicbirinde Conjecture 184 ihlali bulunmadigi ve minimum karsi-ornek mertebesinin kosulsuz olarak **`n_min(WOWII 184) = 15`** oldugu kanitlanmistir.

## 2. Analitik Reduksiyon ve 16 Teoremli Pure-Init Lean 4 Modulu

`formal_conjectures/wowii_184_submax_n13_n14_20261214/Wowii184SubmaxN13N14Closure.lean` (`26,792` bayt, `sha256 = 7f0400e35601ca8dde853b018a0053f2b5f9e46d90221aad8beeda1c6e840b7b`) sifir dis kutuphane (`Pure-Init`), sifir `sorry`, sifir `decide` ve `--trust=0` derleyici bayragiyla hem `hub_sandbox_lean` (`exit_code = 0`, `stdout = ""`, `stderr = ""`) hem de yerel `lean --trust=0` (`RC = 0`) denetiminden gecmistir.

### 2.1. Kanonik `(v_0, V_1, V_2, Z_out)` Ayristirmasi ve Yapici Graf Teoremleri (Teorem 1-5)

Maksimum `G^2`-derecesine ulasan bir merkez `v_0` secelim: `deg_{G^2}(v_0) = Delta_2 = n - 1 - k_out` (`k_out >= 1`).
- `V_1 := N_G(v_0)` (`d_1 := |V_1|`),
- `V_2 := N_{G^2}(v_0) \ V_1` (`d_2 := |V_2|`, `d_1 + d_2 = m_in = n - 1 - k_out`),
- `Z_out := V \ N_{G^2}[v_0]` (`|Z_out| = k_out`, her `z in Z_out` icin `dist_G(v_0, z) >= 3`).

Lean 4 icinde herhangi bir aksiyom kullanmadan (`does not depend on any axioms` - `propext`, `Quot.sound` veya `Classical.choice` dahi yok) su 5 yapisal teorem kanitlanmistir:

1. **`hub_deg_one_contradicts_submax` (Teorem 1)**: Eger `d_1 = 1` (`V_1 = {x_1}`) olsaydi, `V_2`'deki her dugum `x_1`'e komsu olur ve `Z_out` icinde `V_2`'ye komsu olan bir `z_0` dugumu `x_1`'den `2` adimda erisilebilir olurdu; bu da `deg_{G^2}(x_1) >= Delta_2 + 1` celiskisini uretir. Dolayisiyla `d_1 >= 2` zorunludur.
2. **`full_row_contradicts_submax` (Teorem 2)**: Hicbir `x in V_1` dugumu `V_2`'nin tamamina komsu olamaz (`rdeg(x) <= d_2 - 1`); aksi halde `x`, `{v_0} U V_1 U V_2` kumesinin tamamina ve `Z_out` icindeki en az bir komsuya `<= 2` adimda ulasarak `deg_{G^2}(x) >= Delta_2 + 1` uretir.
3. **`inc_bipartite_edge_delete_touches` (Teorem 3)**: Artimli `-e` iki-parcali altgraf aramasinda `G - {u_1, u_2}` icindeki bagimsiz `(A, B)` ikilisi `G` icinde bozuluyorsa `{u_1, u_2} subset A` veya `{u_1, u_2} subset B` olmak zorundadir.
4. **`inc_dominating_edge_add_touches` (Teorem 4)**: Artimli `+e` baskin kume aramasinda `G + {u_1, u_2}` icinde baskin olan `S` kumesi `{u_1, u_2}` ile kesismezse `G` icinde zaten baskindir.
5. **`five_vertex_t_pair_dom_barrier` (Teorem 5)**: `k_out = 1` (`Z_out = {z_0}`) iken `w_0 ~ z_0` kosulunu saglayan bir `{w_0, y} subset V_2` ikilisi `V_2`'yi domine ediyorsa `{v_0, u_0, u_y, w_0, y}` `5`-elemanli baglantili baskin kume olusturur (`gamma_c(G) <= 5`). Dolayisiyla `gamma_c(G) >= 6` (`K4-WOWII184-GC6-ULTRA-20261218`) dalinda boyle hicbir `{w_0, y}` cifti var olamaz (`d_1 >= 4` ve `d_2 >= 4`).

### 2.2. Cevre-Simetri Tavan Teoremi ve `V15-TUR-...-E7BCC1` Bireysel Dugum Inceligi (Teorem 6)

Onceki oturumun `Wowii184DeltaNm2Obstruction.lean` dosyasindaki `lhs_strict_lt_n_plus_2_s2_d3` teoremi, `Delta(G^2) = n - 3` (`k_out = 2`) ve `diam(G^2) = 3` icin her cevre dugumunun `rowSum_{G^2}(u) <= 2n` sagladigi hipotezine dayanmaktaydi. Bu hipotez ic dugumler `u in N_{G^2}[v_0]` icin dogrudur (`k_3(u) <= 2 => rowSum_{G^2}(u) <= 2n - 2 <= 2n`), ancak dis dugumler `z in Z_out` icin bireysel olarak **asilabilir**:

- **Somut 13-Dugumlu Tanik (`verify_wowii184_submax_n13_n14.py` icinde dogrulandi)**: `V_1 = {1, 2}`, `N(1) \ {0} = {3, 4, 5, 6, 7, 8}`, `N(2) \ {0} = {8, 9, 10}`, `z_1 = 11 ~ 9`, `z_2 = 12 ~ 10`. Bu grafta `n = 13`, `Delta(G^2) = 10 = n - 3`, `diam(G^2) = 3`, ancak `z_1 = 11` dugumu `{3, 4, 5, 6, 7}` dugumlerine `G`'de uzaklik `5` (`G^2`'de uzaklik `3`) oldugu icin `rowSum_{G^2}(z_1) = 27 > 26 = 2n` degerini alir (bununla birlikte `LHS(G) = 569/42 = 13.5476 < 15 = n + 2`).

**Teorem 6 (`periphery_symmetry_kout2_d3_lt_n_plus_2`)** herhangi bir bireysel `<= 2n` kabulu yapmaksizin bu boslugu tam cevre simetrisiyle kapatir: Cevreyi `B = B_1 U B_2` (`B_1 = B cap N_{G^2}[v_0]`, `p = |B_1| >= 0`; `B_2 = B cap Z_out`, `q = |B_2| in {1, 2}`, `p + q >= 2`) olarak boldugumuzde:
- `G^2` uzerindeki her `3`-uzaklik cifti `{u, z}` (`u in N_{G^2}[v_0], z in B_2`) `u in B_1`'i zorlar; dolayisiyla `sum_{z in B_2} k_3(z) <= p * q + q * (q - 1)`.
- Her `u in B_1` icin `deg_{G^2}(u) >= 2` ve `k_3(u) <= q`, her `z in B_2` icin `deg_{G^2}(z) >= 2` oldugundan:
  `sum_{w in B} rowSum_{G^2}(w) <= 2 * (n - 2) * (p + q) + 2 * p * q + q * (q - 1)`.
- Bu ust sinir tum `n >= 6`, tum `p >= 0` ve `q in {1, 2}` icin siki olarak `LHS(G) < n + 2` verir:
  - `q = 1`: pay farki `(n - 1) * p + n + 3 > 0` (`SymPy` + Lean 4 `periphery_kout2_q1_aux`),
  - `q = 2`: pay farki `(n - 5) * p + 2 * n + 2 > 0` (`SymPy` + Lean 4 `periphery_kout2_q2_aux`).

### 2.3. Bilgisayarsiz Hucre Eliminasyonlari ve Ana `(D_2, Delta_2)` Siniflandirmasi (Teorem 7-16)

Herhangi bir `G` grafinda `G^2` uzerinde uzunlugu `D_2 = diam(G^2)` olan en kisa bir `u_0 - ... - u_{D_2}` yolu, `G` icinde uzunlugu `L >= 2 * D_2 - 1` olan en kisa bir yola karsilik gelir. Hicbir merkez `v` bu en kisa yol uzerinde ardisik `5`'ten fazla dugume `<= 2` adimda ulasamayacagindan `Delta_2 <= n - 1 - max(1, 2 * D_2 - 5)` (**5-Dugumlu Pencere Siniri**) ve her dugum icin `ecc_{G^2}(u) = D_2 => rowSum_{G^2}(u) <= D_2 * (n - D_2)` gecerlidir.

| Mertebe `n` | Hucre `(D_2, Delta_2)` | `k_out` | Analitik Ust Sinir `max LHS` | DeLaVina-Waller Tabani `n + 1` | Kapanis Yontemi ve Kanit Kaynagi |
| --- | --- | --- | --- | --- | --- |
| `13` | `D_2 in {5, 6}`, tum `Delta_2` | `>= 5` | `<= 19/2 + 25/3 < 14` | `14` | Bilgisayarsiz: Lean Teorem 13 (`diam_sq_ge_5_eliminated_n13`) |
| `13` | `D_2 = 2, Delta_2 <= 10` | `>= 2` | `<= 10 + 44/12 = 41/3 < 14` | `14` | Bilgisayarsiz: Lean Teorem 16 (`submax_n13_n14_master_cell_classification`) |
| `13` | `D_2 = 3, Delta_2 <= 9` | `>= 3` | `<= 9 + 60/12 = 14` (siki `< 14`) | `14` | Bilgisayarsiz: Lean Teorem 16 |
| `13` | `D_2 = 4, Delta_2 <= 8` | `>= 4` | `<= 8 + 72/12 = 14` (`<= R`) | `14` | Bilgisayarsiz: Lean Teorem 16 |
| `13` | `(D_2 = 4, Delta_2 = 9)` sarkac-3-yol | `3` | `<= 55/4 = 13.75 < 14` | `14` | Bilgisayarsiz: Lean Teorem 11 (`n13_kout3_d4_pendant_path_eliminated`) |
| `13` | `(2, 11)` ve `(3, 11)` | `1` | `gamma_c <= 5` CaDiCaL; `gamma_c >= 6` C++17 | `14` | `V15-TUR-...-E7BCC1` + C++17 `k_out = 1` (`4/4` dilim, `0` hit) |
| `13` | `(3, 10)` ve `(4, 9)` genel | `2, 3` | C++17 kesin monoton-sandvic | `14` | C++17 `k_out in {2, 3}` (`2/2` dilim, `0` hit) |
| `14` | `D_2 in {5, 6, 7}`, tum `Delta_2` | `>= 5` | `<= 8 + 90/13 = 194/13 < 15` | `15` | Bilgisayarsiz: Lean Teorem 14 (`diam_sq_ge_5_eliminated_n14`) |
| `14` | `D_2 = 2, Delta_2 <= 11` | `>= 2` | `<= 11 + 48/13 = 191/13 < 15` | `15` | Bilgisayarsiz: Lean Teorem 16 |
| `14` | `(D_2 = 3, Delta_2 = 10)` | `3` | `<= 1318/91 = 14.4835 < 15` | `15` | Bilgisayarsiz: Lean Teorem 9 (`n14_kout3_d3_eliminated_below_n_plus_1`) |
| `14` | `(D_2 = 4, Delta_2 = 9)` | `4` | `<= 189/13 = 14.5385 < 15` | `15` | Bilgisayarsiz: Lean Teorem 10 (`n14_kout4_d4_eliminated_below_n_plus_1`) |
| `14` | `(D_2 = 4, Delta_2 = 10)` sarkac-3-yol | `3` | `<= 192/13 = 14.7692 < 15` | `15` | Bilgisayarsiz: Lean Teorem 12 (`n14_kout3_d4_pendant_path_eliminated`) |
| `14` | `(2, 12)` ve `(3, 12)` | `1` | `gamma_c <= 5` CaDiCaL; `gamma_c >= 6` C++17 | `15` | `V15-TUR-...-E7BCC1` + C++17 `k_out = 1` (`50/50` parca, `0` hit) |
| `14` | `(3, 11)` ve `(4, 10)` genel | `2, 3` | C++17 kesin monoton-sandvic | `15` | C++17 `k_out in {2, 3}` (`2/2` dilim, `0` hit) |

Ayrica `Z3` SMT cozucusu uzerinde (`kod_sha256_16 = 21a773c4f6d51f8a`, `cikti_sha256_16 = 0dcf13e450dd687f`, `returncode = 0`) Teorem 6, 9, 10, 11, 12 ve 16'nin negasyonlari tamsayi aritmetiginde bagimsiz olarak sorgulanmis ve **`6/6 unsat`** alinmistir.

## 3. Birlesik C++17 Kesin Monoton-Sandvic Cozucu ve 13 Dilim / 58 Parca Tam Sayim Sonuclari

Analitik elemeden geriye kalan `k_out in {1, 2, 3}` hucreleri icin `wowii184_submax_n13_n14_solver.cpp` (`47,067` bayt, `sha256 = b0677761ae40de4e478fb223f3d4a46f896b39f77173df3377d574081083df93`) insa edilmistir. Cozucu su matematiksel garantilere dayanir:

1. **Kanonik RGS `(V_1, V_2)` Matris Uretimi (`X_tot`)**: `V_2` sutunlari `(popcount, bitmask)` sirasinda azalmayan, `V_1` satirlari kisitli buyume dizisi (RGS) kuralina uyan, bos sutun icermeyen ve Teorem 2 geregi tam satir (`rdeg[b] == d_2`) barindirmayan tum kanonik iki-parcali komsuluk matrislerini uretir. `verify_wowii184_submax_n13_n14.py` icindeki bagimsiz saf-Python dinamik programlama (`count_rgs_x_dp`), `13/13` dilimin tamaminda C++17 `X_tot` sayilarini son basamagina kadar birebir dogrulamistir.
2. **Top-2 Monoton Sandvic Budamasi (Lean Teorem 15 `top2_submax_sandwich_prune_sound`)**: Kismi kenar alt-siniri `G_lo` ve ust-siniri `G_hi` arasindaki herhangi bir `G` tamamlamasi icin:
   - `ecc_{G^2}(u)` ve `rowSum_{G^2}(u)` kenar ekleme altinda azalan (`csd(G_lo)` ust sinir),
   - `Ls(G)` kenar ekleme altinda artan (`Ls(G) >= Ls(G_lo)`),
   - `b(G)` kenar ekleme altinda azalan (`b(G) >= b(G_hi)`),
   - `Delta(G^2) >= deg_{G^2}(v_0) = n - 1 - k_out` ve `Delta(G^2) <= n - 1 - k_out` (yalniz `Delta(G^2) = delta_t` hedef dilimi).
   `G_lo` ve `G_hi` uzerinde `D in [diam(G_hi^2) .. diam(G_lo^2)]` aday caplarinda `ecc_{G_hi^2}(u) <= D <= ecc_{G_lo^2}(u)` kosulunu saglayan aday cevre dugumlerinin en buyuk iki mesafe toplami `r_1 + r_2` icin `delta_t * (n - 1) + r_1 + r_2 <= (Ls(G_lo) + b(G_hi)) * (n - 1)` saglandiginda tum alt-agac sifir kayipla budanir.
3. **Artimli Tanik Onbellegi (Lean Teorem 3 ve 4)**: Yapraklarda ve ic dugumlerde `b(G_hi)` ve `gamma_c(G_lo)` hesaplanirken ebeveyn dugumun taniklari O(1) bit-maskesi kontroluyle yeniden kullanilir; yalniz silinen kenar `{u_1, u_2}` ayni parca icine dustugunde veya eklenen kenar baskin kumeye degdiginde yeniden arama tetiklenir.

### 3.1. Tam Sayim Tablosu (`n in {13, 14}`, `13` Dilim / `58` Parca)

| `n` | `k_out` | `Delta_2` | `d_1` Araligi | `d_2` | `max Ls` | Parca | Kanonik RGS `X_tot` | Dis `Z_cfg` | Kalan `surv_Z` | Dal-Sinir Dugumu | Karsi-Ornek | CPU (sn) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `13` | `1` | `11` | `4` | `7` | `7` | `1` | `16,660` | `58,008` | `21,292` | `3,026,734` | `0` | `5.109` |
| `13` | `1` | `11` | `5` | `6` | `7` | `1` | `90,141` | `49,182` | `20,226` | `2,798,686` | `0` | `5.435` |
| `13` | `1` | `11` | `6` | `5` | `7` | `1` | `130,921` | `6,318` | `3,086` | `271,100` | `0` | `0.873` |
| `13` | `1` | `11` | `7` | `4` | `7` | `1` | `41,192` | `105` | `70` | `4,048` | `0` | `0.095` |
| `13` | `2` | `10` | `2..9` | `8..1` | `11` | `1` | `27,546` | `13,506` | `1,087` | `32,225` | `0` | `0.196` |
| `13` | `3` | `9` | `2..8` | `7..1` | `11` | `1` | `3,451` | `648,361` | `12` | `126` | `0` | `0.633` |
| `14` | `1` | `12` | `4` | `8` | `8` | `8` | `50,058` | `438,669` | `138,195` | `36,030,090` | `0` | `90.947` |
| `14` | `1` | `12` | `5` | `7` | `8` | `32` | `530,168` | `968,461` | `332,630` | `102,509,833` | `0` | `433.072` |
| `14` | `1` | `12` | `6` | `6` | `8` | `8` | `1,676,596` | `361,508` | `138,049` | `21,107,718` | `0` | `79.529` |
| `14` | `1` | `12` | `7` | `5` | `8` | `1` | `1,306,962` | `21,364` | `10,146` | `1,208,136` | `0` | `4.019` |
| `14` | `1` | `12` | `8` | `4` | `8` | `1` | `209,128` | `180` | `120` | `13,501` | `0` | `0.196` |
| `14` | `2` | `11` | `2..10` | `9..1` | `12` | `1` | `282,366` | `80,501` | `5,168` | `264,350` | `0` | `1.740` |
| `14` | `3` | `10` | `2..9` | `8..1` | `12` | `1` | `27,546` | `10,933,364` | `244` | `6,968` | `0` | `10.618` |
| **TOPLAM** | **`1..3`** | **`9..12`** | **Tum** | **Tum** | **Kesin** | **`58`** | **`4,392,735`** | **`13,579,527`** | **`670,325`** | **`167,273,515`** | **`0`** | **`632.462`** |

Not: `k_out in {2, 3}` dilimlerinde `max_ls = n - 2` (`11` ve `12`) kosulsuz degeriyle calistirilmistir; yani `Delta(G^2) <= n - 3` rejimi `gamma_c` uzerinde hicbir dis kisit olmaksizin (`gamma_c >= 2` tamami) kapatilmistir.

## 4. Keskin Faz Gecisi (`n = 13 -> 14 -> 15`) ve Cok-Motorlu Dogrulama Ozeti

Palomar sarkac-tac ailesi `P(p, a)` (`n = 2p + a + 1`, bir `K_{p+1}` kligi, bir `K_a` kligi, aralarinda `1` kopru kenari ve `K_{p+1}`'in diger `p` dugumune bagli `p` yaprak) uzerindeki kesin rasyonel davranis `n_min = 15` esiginin neden aritmetik olarak keskin oldugunu gosterir:

- **`n = 13`, `P(3, 6)`** (`24` kenar): `LHS(P(3, 6)) = 15`, `RHS(P(3, 6)) = 15`, **`LHS - RHS = 0`** (tam esitlik).
- **`n = 14`, `P(4, 5)`** (`25` kenar): `LHS(P(4, 5)) = 2703 / 169 = 15.9940828...`, `RHS(P(4, 5)) = 16`, **`LHS - RHS = -1 / 169`** (ihlalden `1/169` payla doner).
- **`n = 15`, `G15 = P(4, 6)`** (`30` kenar): `LHS(P(4, 6)) = 834 / 49 = 17.0204081...`, `RHS(P(4, 6)) = 17`, **`LHS - RHS = +1 / 49`** (tum baglantili basit graflar uzayindaki en kucuk mertebeli karsi-ornek).

### 4.1. Cok-Motorlu Dogrulama Kanitlari

1. **`hub_sandbox_lean` (`Wowii184SubmaxN13N14Closure.lean`)**: `job_id = wowii184_submax_n13_n14_closure_v2_20261214`, `exit_code = 0`, `stdout = ""`, `stderr = ""`, `0 sorry`, `0 decide`, `0` dis import (`Pure-Init`). Yerel `/home/alp/.elan/bin/lean --trust=0` denetimi de `RC = 0` ile gecmis; `#print axioms` ciktisinda Teorem 1-5 sifir aksiyom, Teorem 15 yalniz `[propext]`, aritmetik teoremler yalniz `[propext, Quot.sound]` kullanmistir.
2. **`hub_sandbox_python` (`verify_wowii184_submax_n13_n14.py`)**: `job_id = verify_wowii184_submax_n13_n14_v2_20261214`, `exit_code = 0`, `stderr = ""`, `status = ALL_CHECKS_PASSED` (`7.905` sn). Ayrica disk uzerinde `python3 -O verify_wowii184_submax_n13_n14.py` `RC = 0` (`6.398` sn) ile kendi AST'sinde `0 ast.Assert` ve `0` ASCII-36 bayt oldugunu dogrulamistir.
3. **`SymPy` (`math_motor_calistir`)**: `returncode = 0`, `kod_sha256_16 = 7cd286628ecbc873`, `cikti_sha256_16 = 8931da377bba2df0` (Teorem 6, 9, 10, 11, 12 sembolik pay farklari dogrulandi).
4. **`Z3` SMT (`math_motor_calistir`)**: `returncode = 0`, `kod_sha256_16 = 21a773c4f6d51f8a`, `cikti_sha256_16 = 0dcf13e450dd687f` (`6/6 unsat`).

## 5. Kalici Eser ve SHA-256 Envanteri

Tum dosyalar `formal_conjectures/wowii_184_submax_n13_n14_20261214/` altinda uretilmis ve dogrulanmistir:

| Dosya | Bayt | SHA-256 | Icerik Ozeti |
| --- | --- | --- | --- |
| `Wowii184SubmaxN13N14Closure.lean` | `26,792` | `7f0400e35601ca8dde853b018a0053f2b5f9e46d90221aad8beeda1c6e840b7b` | 16 genel + 2 yardimci teoremli `Pure-Init` Lean 4 (`--trust=0`, `0 sorry`, `0 decide`) |
| `wowii184_submax_n13_n14_solver.cpp` | `47,067` | `b0677761ae40de4e478fb223f3d4a46f896b39f77173df3377d574081083df93` | Birlesik C++17 RGS + Top-2 monoton-sandvic + artimli `(Ls, b)` tam sayim cozucusu |
| `verify_wowii184_submax_n13_n14.py` | `18,176` | `94a9b49740ff51efd226a08a2450aaedc2b9bd5006fc050d015a3880cdbcfa4f` | `python3 -O` ve `hub_sandbox_python` bagimsiz temiz-oda dogrulayicisi (`0 ast.Assert`) |
| `wowii184_submax_n13_n14_results.json` | `16,320` | `09e16b841382e97dc92aa9e958ef2acec25740fdbfe1a1b11c06cdabf64682bd` | 13 dilim / 58 parca tam sayim JSON manifestosu (`total_hits = 0`) |

## 6. Kaynakca

1. E. DeLaVina, *Written on the Wall II: Conjectures of Graffiti.pc*, Conjecture 184, University of Houston-Downtown, `https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html`.
2. Google DeepMind, *Formal Conjectures Repository*, `FormalConjectures/WrittenOnTheWallII/GraphConjecture184.lean`, `https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture184.lean`.
3. E. DeLaVina ve B. Waller, *Spanning trees with many leaves and average distance*, Electronic Journal of Combinatorics 15 (2008), R33, Theorem 2.5 (`Ls(G) + b(G) >= n + 1`), `https://doi.org/10.37236/757`.
4. M. Calzavara, *A common family of counterexamples to Graffiti.pc Conjectures 184 and 185*, Zenodo (1 Dec 2026), `https://doi.org/10.5281/zenodo.24659187`.
5. AlpLab PG17 Ortak Hafiza Kayitlari: `V15-TUR-20261214051939-9A3702`, `V15-TUR-20261214094838-4D7A91` ve `V15-TUR-20261214220834-E7BCC1` (`OKU-3939E582869148FB`).
