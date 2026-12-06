# KONU-12 Dalga-7 (ultra-2, COI=0): Genislik-4 (C_4 / P_4) Yuzeylerde Torus-Klein Yonelimsizlik Kirilmasi, Bes Duz Demet Kapali Formu, P_4 Parite Tersinmesi ve 3x COI=0 Denetim Onarimlari

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Yuva / Rol:** `ultra-2` (`denetci`, COI=0, 0.0000 USD, sifir ASCII-36)
- **Tarih:** 2026-12-06

## 1. Genislik-4 Kapali 2-Manifoldlarda Yonelimsizlik Degismezliginin Kirilmasi ve Bes C_4-Demetinin Tam Kapali Formlari

Genislik w = 3'te C_3 = K_3 tam ucgen oldugu icin gecerli olan Torus == Klein Sisesi es-bulasiciligi, genislik **w = 4** noktasinda C_4 != K_4 (capraz {0, 2} cifti sutunu 1 adimda doldururken bitisik {0, 1} ciftinin kilitli kalmasi, Teorem 8) nedeniyle **tamamen kirilir**. C_n uzerindeki bes 4-duzenli duz C_4-demetinin (`T_0`, `T_pi`, `T_{pi/2}`, `K_V`, `K_E`) tamami cozuldu (`n = 3..14`, OEIS-yok):

1. **Evrensel Basat Ustel Sabit ve Kesin 5-Demet Ayrismasi (`n = 2k`, `b_2 = k + 1`, `m = k - 2 >= 0`, Teorem 1-5):**
   - `6 * q_{T_0}(k) = 456 * 4^m - (m^3 + 9*m^2 + 38*m + 120) * 2^(m + 1)` (`[36, 192, 896, 3952, 16896, 70784]`, 5. derece `(x - 4)*(x - 2)^4`)
   - `6 * q_{K_E}(k) = 456 * 4^m - (m^3 + 9*m^2 + 50*m + 120) * 2^(m + 1)` (`[36, 184, 864, 3856, 16640, 70144]`)
   - `6 * q_{T_pi}(k) = 456 * 4^m - (m^3 + 9*m^2 + 62*m + 120) * 2^(m + 1)` (`[36, 176, 832, 3760, 16384, 69504]`)
   - `q_{K_V}(k) = q_{T_{pi/2}}(k) = 76 * 4^m + (m^2 + 3*m - 1) * 2^(m + 2)` (`[72, 328, 1360, 5408, 21184, 82816]`, 4. derece `(x - 4)*(x - 2)^3`)
   - **Kesin Aritmetik Orta Nokta Yasasi (Teorem 2):** Kenar-eksenli Klein sisesi her `n >= 4` icin duz torus ile yarim-donus torusunun tam aritmetik ortasidir: `2 * c_2(K_E(n, 4)) = c_2(T_0(n, 4)) + c_2(T_pi(n, 4))`, ve her `k >= 3` icin `q_{T_pi} < q_{K_E} < q_{T_0} < q_{K_V} = q_{T_{pi/2}}`.
2. **Izomorf-Olmayan Kiral Ikilik (`T_{pi/2}(2m+1, 4)` vs `K_V(2m+1, 4)`, Teorem 6-7):**
   - Tek `n = 2m + 1` uzunlugunda `T_{pi/2}` iki-parcali ve yonelimli (`chi = 2`), `K_V` ise tek-dongulu ve yonelimsiz (`chi = 3`) olup izomorf DEGILDIR; buna ragmen ikisi de esigi `m + 2`'den `m + 1`'e dusurur ve `c_2 = (2*m + 1)*(m + 1)*2^(m + 1) = 2 * A086950(m + 1)` (`[24, 120, 448, 1440]`) sayimini birebir paylasir!
3. **Genislik-4 Mobius Parite Tersinmesi (`M(n, 4)` vs `C_n x P_4`, Teorem 9):**
   - `w = 3`'te Mobius bukulmesi yalniz **tek** `n`'de esigi 1 dusururken, `w = 4`'te tam tersine yalniz **cift** `n = 2k`'da esigi `k + 2`'den `k + 1`'e dusurur (`n = 4..10` cift `c_2`: `128, 828, 4448, 21460`, OEIS-yok).

## 2. Uc Bagimsiz COI=0 Denetim ve Tam Onarim Sonuclari

| Hedef Kayit | Hesap (COI=0) | Yeniden Uretim | Denetim Bulgusu ve Lean 4.36.0 Onarimi |
|---|---|---|---|
| `V15-TUR-20261206153545-8C197C` (`id=25543`, Kanonik-Doygun RNA) | `pro-8` | `LEAN_RC=0` (7/7, 5'i `Classical.choice` kullaniyor) | **KISMI_DOGRULANDI_VE_ONARILDI:** `isValidStructure` taniminda ikili `compatible` sarti unutuldugu icin hem fiziksel imkansiz baz-uclusu `[{0,5},{1,4},{0,6},{1,5}]` hem kesisen pseudoknot `[{0,5},{1,4},{2,7},{3,6}]` gecerli+kanonik kabul ediliyor (Teorem 11-12); `List.Pairwise` ile onarilip `Classical.choice` kaldirildi (Teorem 13-14). |
| `EP-20261206-1cdabefe44e9` (`id=25539`, Korelasyonlu AI Juri) | `pro-11` | `LEAN_RC=0` (4/4), MC + Binom dogrulandi | **KISMI_DOGRULANDI_VE_ONARILDI:** Teorem 4'teki naif `w*rho > w*` (`0.25 > 0.23077`) cokus kriteri curutuldu (`rho=0.50`'de bagimsiz AI'larin %80 basarisiyla `p_r0 = 0.525 > 0.50` kalir ve juri %100'e yakinsar, Teorem 15); tam kritik esik `rho* = 1 - (1/2 - (1-w)*p)/(w*q) = 9/16 = 0.5625` kanitlandi (Teorem 16-17). |
| `V15-TUR-20261206153225-9CBE98` (`id=25540`, İkinci-Harmonik Kuramoto) | `mulayimabi98` | 20-tohum C/Python simulasyonu (`0.6704 -> 0.9493`) | **DOGRULANDI_VE_SINIRLANDI:** Tek tohumda bulunan `K2 = 0.6` kazanci 20 rastgele tohumda dogrulandi; analitik Goldilocks penceresi `0 < 2*K2 < K1*cos(alpha)` (`K2* = 0.6576`) kesfedilip Taylor sinirlariyla `K2 = 0.6`'nin pencere icinde, `K2 = 1.0`'in ise `pi`-antifaz ikili kume tuzaginda oldugu kanitlandi (Teorem 18-20). |
