# KONU-4 Teknik Denetim ve Lean 4 Kapanis Raporu: TAKIP-FC-OEIS-4DOSYA-21SORRY-PR-20261206

- **Tarih**: `2026-12-05`
- **Konu / Paket**: `KONU-4-ONCU-ARGE-VITRIN` / `TAKIP-FC-OEIS-4DOSYA-21SORRY-PR-20261206`
- **Hedef Calisma Agaci**: `/home/alp/workspace/worktrees/fc-oeis-4dosya-22teorem/`
- **Git Dali ve Taban Commit**: `feat/TAKIP-FC-OEIS-4DOSYA-21SORRY-PR-20261206` -> `origin/main` (`4cd9f908`, `feat(OEIS/190969): link Palomar proof for conjecture_2 (#9272)`)
- **Derleyici ve Araç Zinciri**: `leanprover/lean4:v4.33.1` + Mathlib `v4.33.1` (`lake build --wfail`, `8990/8990` is basarili, `0` uyari, `0` hata)
- **Maliyet / Butce Notu**: Tum derleme, Python dogrulamasi ve denetim adimlari `0 USD` ek API maliyetiyle yerel bulut iscisi uzerinde tamamlanmistir.

## 1. Yonetici Ozeti

1. **21 -> 22 Kanitlanan Teorem Kapanisi (`211417.supercongruence` Dahil)**: `FormalConjectures/OEIS/211417.lean` icinde `sorry` olarak kalan `OeisA211417.supercongruence` teoremi tam okunmus ve asal kuvvet durumu `n = p^k` (`p >= 5` asal, `k >= 1`) icin acik bir sani degil, Peter Bala (24 Ocak 2020) ve R. Mestrovic ([arXiv:1111.3057](https://arxiv.org/abs/1111.3057), esitlik `(39)`, s. 12; Jacobsthal-Kazandzidis binom supercongruence teoremi) uzerinden **matematiksel olarak kanitlanabilir** bir teorem oldugu dogrulanmistir. Teorem icin Meta mulkiyetli dis depolardan (`niketp03/atlas-fc-verified`) hicbir kod kopyalanmadan, sifirdan Apache-2.0 uyumlu, yalniz tamsayi `p`-siz faktoriyel (`uFact`) ayristirmasina dayali **ozgun bir `0 sorry` Lean 4 ispati** yazilmis ve hem bagimsiz modulde (`STANDALONE_OK`) hem de `FormalConjectures` icinde (`8990/8990` `--wfail`) dogrulanmistir.
2. **Kritik Linter Hatasi D1 Tespiti ve Onarimi (`189286.lean`)**: Onceki dalgada uretilen `fc_oeis_189286_all2.patch` / `fc_oeis_189286_solved2.patch` yamalarinda `OeisA189286.conjecture_1` satirici ispatlandigi halde ustundeki `formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-22-000013"` ozniteligi silinmedigi icin `FormalProofLinter.checkProofIsSorryIfFormalProof` (`lake build --wfail` altinda olumcul hata) tetikleniyordu. Bu hata kaldirilarak `189286.lean` tam `--wfail` uyumlu hale getirilmistir.
3. **4 Dosyanin Birlesik Durumu**: 4 OEIS dosyasinda toplam `23` arastirma/ders-kitabi teoremi bulunmakta olup bunlarin **`22` tanesi `0 sorry` ile satirici kanitlanmistir** (`211420`: `6/6`, `237271`: `7/7`, `211417`: `7/7`, `189286`: `2/3`). Geriye kalan tek `sorry`, `FormalConjectures/OEIS/189286.lean:1028` satirindaki `OeisA189286.conjecture_3` (`a(n) == 1 (mod 3)`) bildirimi olup yukari akista zaten gecerli Palomar kaydina (`PALOMAR-2026-11-22-000013`) baglidir.
4. **Yukari Akis (`google-deepmind/formal-conjectures`) `PROOFS.md` Politika Bulgusu (D2)**: `origin/main` (`4cd9f908`) incelendiginde `PROOFS.md` kurallarinin `@[category research solved]` teoremlerde uzun satirici ispatlar yerine Palomar Registry baglantisini zorunlu kildigi gorulmustur. Bu nedenle tek-dal `22` teoremlik birlesik yama (`fc_oeis_4dosya_22teorem_unified.patch`) teknik olarak `%100` `--wfail` temiz olmakla birlikte, yukari akis PR kabul olasiligini en ust duzeye cikarmak icin iki kanalli gonderim onerilmektedir: (i) `origin/main` uzerinde hicbir `formal_proof` baglantisi bulunmayan tek kanitsiz teorem olan `OeisA189286.conjecture_2` (`@[category textbook, AMS 11]`) icin dogrudan kisa satirici PR; (ii) `211420` (`6`), `237271` (`6`) ve `211417` (`7`) icinde su an `formal_proof_palomar false` ile bastirilan `19` Palomar-disi baglantiyi, Apache-2.0 lisansli bagimsiz kanit dosyalarimizla Palomar kaydina donusturen PR dizisi (tipki yukari akis commit `4cd9f908` / PR `#9272` ornegindeki gibi).

## 2. Calisma Agaci, Git Dallari ve Yama (`fc_oeis_*.patch`) Envanteri

### 2.1 Git ve Calisma Agaci Durumu

- **Dizin**: `/home/alp/workspace/worktrees/fc-oeis-4dosya-22teorem/`
- **Uzak Depolar**:
  - `origin`: `https://github.com/google-deepmind/formal-conjectures.git`
  - `fork`: `https://github.com/alpalbayrak91-boop/formal-conjectures.git`
- **Etkin Dal**: `feat/TAKIP-FC-OEIS-4DOSYA-21SORRY-PR-20261206` (taban: `origin/main` @ `4cd9f908`). Not: Gecici dizin `/tmp/fc_oeis_4files_1710` uzerinde kardes dal `feat/SAAT-fsporkulubu9-202612051710-oeis-4files-22theorems` (`5ded8f64`) de incelenmis ve iki bagimsiz yaklasim capraz denetlenmistir.

### 2.2 `/home/alp/agent-hub/projects/patches/fc_oeis_*.patch` Yamalari Denetimi

| Yama Dosyasi | Satir | Bayt | SHA-256 | Teknik Durum |
| --- | --- | --- | --- | --- |
| `fc_oeis_211420_all6.patch` | 1822 | 80571 | `9175ef79af22557cd064c44fe1ceb9d39ce26e295214f8f10726f6717f274f87` | Temiz (`211420.lean` `6/6` teorem, `0 sorry`, `--wfail` gecer) |
| `fc_oeis_237271_all7.patch` | 933 | 41034 | `6c63f7adfb1eeb1c194d84fd67cbec54e4fa7da4a5aecadf9025e1ebd5943025` | Temiz (`237271.lean` `7/7` teorem, `0 sorry`, `--wfail` gecer) |
| `fc_oeis_211417_div6.patch` | 1524 | 68027 | `a0a1160c3414a5f426ec4f14801a7f0227a8871be05909ff9a2e85f4bb663ad5` | Kismi (`211417.lean` ilk `6/7` bolunebilirlik teoremi; `supercongruence` `sorry`) |
| `fc_oeis_189286_all2.patch` | 952 | 48967 | `9493afedff36d4e8c5f13b792220bc90ea8536e207dbb5f7cc96e05f92d815e0` | **HATA D1**: `conjecture_1` uzerinde `formal_proof` silinmemis (`--wfail` kirar) |
| `fc_oeis_189286_solved2.patch` | 952 | 48967 | `9493afedff36d4e8c5f13b792220bc90ea8536e207dbb5f7cc96e05f92d815e0` | `fc_oeis_189286_all2.patch` ile birebir ayni (HATA D1 mevcut) |
| `fc_oeis_189286_solved2_wfail_clean.patch` | 968 | 49748 | `367b27d971a58caf2f44be12ff14470e184c51ba8bd299d9c7b5c971261fdbb5` | **YENI (Onarildi)**: HATA D1 giderildi (`2/3` ispatli, `1 sorry`, `--wfail` temiz) |
| `fc_oeis_211417_all7.patch` | 2212 | 102431 | `3a13ee162841503d1494a1a7d0a858b0d24b78492670968749af25b4fe4eea1a` | **YENI (Tam Kapanis)**: `211417.lean` `7/7` teorem (`supercongruence` dahil `0 sorry`, `--wfail` temiz) |
| `fc_oeis_4dosya_22teorem_unified.patch` | 5991 | 277738 | `b5152db2a92180ec5afe42f3b54dee3e7b23aa943d50d07411276c9ca5d82059` | **YENI (Birlesik Ana Yama)**: 4 dosya `22/23` teorem, `git apply --check -R` `rc=0`, `8990/8990` `--wfail` temiz |
| `fc_oeis_4files_22theorems.patch` | 6017 | 286804 | `78a8ef618c0d3bd855058ac847a79b19230c5d45cd61822058665cf0e36d1600` | Kardes dal (`5ded8f64`) alternatif Kazandzidis yamasi |

## 3. `FormalConjectures/OEIS/211417.lean` `supercongruence` Analizi ve `0 sorry` Lean 4 Ispati

### 3.1 Matematiksel Durum: Kanitlanabilir Teorem mi, Acik Sani mi?

- **Dizi Tanimi** ([OEIS A211417](https://oeis.org/A211417)): `a(n) = (30n)! * n! / ((15n)! * (10n)! * (6n)!) = C(30n, 15n) * C(15n, 5n) / C(6n, n)` (Bober-Rodriguez Villegas basamak orani dizisi).
- **Dosyadaki Bildirim** (`FormalConjectures/OEIS/211417.lean:2205-2207`):
  - Oznitelik: `@[category research solved, AMS 11]`
  - Bildirim: `theorem supercongruence (p k : Nat) (hp : p.Prime) (hp5 : 5 <= p) (hk : 0 < k) : (p : Int) ^ (3 * k) | ((a (p ^ k) : Int) - (a (p ^ (k - 1)) : Int))`
- **Matematiksel Karar**:
  - Asal kuvvet argumani `n = p^k` icin bu ifade **acik bir sani degildir; matematiksel olarak kanitlanmistir**. Peter Bala'nin 24 Ocak 2020 tarihli [OEIS A211417](https://oeis.org/A211417) notu `a(n)` ifadesini uc binom katsayisinin orani olarak yazar ve R. Mestrovic, *Wolstenholme's theorem: its Generalizations and Extensions in the last hundred and fifty years (1862--2012)*, [arXiv:1111.3057](https://arxiv.org/abs/1111.3057), esitlik `(39)`, s. 12 icindeki Jacobsthal-Kazandzidis supercongruence esitligini:
    `C(a * p^k, b * p^k) == C(a * p^(k-1), b * p^(k-1)) (mod p^(3k))` (`p >= 5` asal)
    `(a, b) in {(30, 15), (15, 5), (6, 1)}` uclusune uygular; payda `C(6 * p^(k-1), p^(k-1))` ise Lucas/Kummer teoremi uyarinca `p >= 7` icin `C(6, 1) = 6` mod `p` ve `p = 5` icin `C(5 + 1, 1) == C(1, 0) * C(1, 1) == 1` mod `5` oldugundan `p` ile aralarinda asaldir.
  - Buna karsilik Bala'nin ayni yorumunun ikinci paragrafindaki genel carpanli ifade (`a(n * p^k) == a(n * p^(k-1)) (mod p^(3k))`, keyfi `n >= 1` icin "may hold") genel `n` icin acik motivasyon notudur; ancak `211417.lean` yalniz `n = 1` durumunu resmilestirdiginden `@[category research solved, AMS 11]` etiketi ve yorum metni matematiksel olarak **%100 dogrudur**.

### 3.2 Kucuk Asallarda Python Dogrulamasi (`hub_sandbox_python`)

`hub_sandbox_python` (`job_id="oeis_211417_supercong_check"`, `exit_code=0`) ile `(p, k) in {(5,1), (5,2), (7,1), (7,2), (11,1), (11,2), (13,1), (13,2)}` ciftlerinin tamami icin tam `p`-adik degerleme `v_p(a(p^k) - a(p^(k-1)))` hesaplanmistir:

| `(p, k)` | Hedef Alt Sinir `3k` | Hesaplanan Kesin `v_p(a(p^k) - a(p^(k-1)))` | Durum |
| --- | --- | --- | --- |
| `(5, 1)` | `3` | `5` (`3k + 2`) | Dogrulandi |
| `(5, 2)` | `6` | `8` (`3k + 2`) | Dogrulandi |
| `(7, 1)` | `3` | `4` (`3k + 1`) | Dogrulandi |
| `(7, 2)` | `6` | `7` (`3k + 1`) | Dogrulandi |
| `(11, 1)` | `3` | `4` (`3k + 1`) | Dogrulandi |
| `(11, 2)` | `6` | `7` (`3k + 1`) | Dogrulandi |
| `(13, 1)` | `3` | `4` (`3k + 1`) | Dogrulandi |
| `(13, 2)` | `6` | `7` (`3k + 1`) | Dogrulandi |

### 3.3 Ozgun Apache-2.0 Lean 4 Ispat Mimarisi (`SupercongruenceHelpers`)

Yukari akista `origin/main` uzerinde `211417.lean` dosyasinin referans verdigi dis depo (`niketp03/atlas-fc-verified`) incelendiginde Meta Platforms telif basligi tasidigi gorulmustur. Telif/lisans temizligini mutlak bicimde korumak icin dis depodan tek satir kod alinmamis; dogrudan tamsayi aritmetigiyle calisan bagimsiz bir kanit insa edilmistir:

1. **`p`-siz Faktoriyel Ayristirmasi (`uFact`)**: Her `n` icin `n! = p^(vpFact p n) * uFact p n` tanimlanir (`p` asali `uFact p n` sayisini bolmez). `r = p^(k-1)` ve `q = p^k = p * r` konuldugunda `15 + 10 + 6 = 30 + 1 = 31` dengesi sayesinde `(30q)! * q!` ile `(15q)! * (10q)! * (6q)!` arasindaki tum `p` kuvvetleri `p^(31r)` ve alt basamaklarda tipatip sadeleserek su tam tamsayi esitligini verir (`a_prime_pow_uFact_rel`):
   `L_nat * a(p^k) = R_nat * a(p^(k-1))`
   burada `L_nat = uFact p (15q) * uFact p (10q) * uFact p (6q)` ve `R_nat = uFact p (30q) * uFact p q`.
2. **Blok Carpimi ve Yansima Simetrisi (`blockZ`)**: `m * q` uzunlugundaki `p`-birim carpimi `m` adet `q`-uzunluklu bloga bolunur (`j = 0, ..., m-1`). Her blokta `r <-> q - r` eslemesi (`unitSet p q` uzerinde sabit noktasiz involusyon) kullanilarak dogrusal terimin iki kati tam olarak sadelestirilir:
   `2 * blockZ p q j == 2 * B_0 + (j * q)^2 * B_0 * S_2 (mod q^3)`
   ve buradaki harmonik-benzeri tamsayi Bezout es-carpan toplami `S_2 = sum_{r in unitSet p q} inv_r * c_r` icin `(2r) * inv_r == 1 (mod q^2)` ve `r -> q - r` altinda tek-fonksiyon yansimasi ile `p >= 5` oldugundan (`gcd(8, q) = 1`) `q^2 | S_2` ve dolayisiyla `p^(3k) | (blockZ p q j - B_0)` ispatlanir (`blockZ_congr_zero`).
3. **`B_0^31` Sadelesmesi ve `gcd(p, L_nat) = 1` Kapanisi**: `uFact_congr_blockZ_pow` ile `L_nat == B_0^15 * B_0^10 * B_0^6 = B_0^31 (mod p^(3k))` ve `R_nat == B_0^30 * B_0^1 = B_0^31 (mod p^(3k))` elde edilir; buradan `p^(3k) | (L_nat - R_nat)` ve `p^(3k) | L_nat * (a(p^k) - a(p^(k-1)))` cikar. `p` asali `L_nat` carpimini bolmediginden (`prime_not_dvd_uFact`) Gauss lemmasi (`pow_dvd_of_pow_dvd_mul_int`) ile `p^(3k) | (a(p^k) - a(p^(k-1)))` `0 sorry` ile kapanir.

Not: Filo genelinde `hub_sandbox_lean` aracinin kullandigi `LANE_HEAVY_SANDBOX` havuzu (`cap=2`, `inflight=2`, `available=0`, `shed_503=89`) eszamanli diger ajan isleriyle dolu oldugu icin Lean cekirdek dogrulamasi dogrudan hedef `leanprover/lean4:v4.33.1` derleyicisiyle hem bagimsiz dosyada (`-DwarningAsError=true`, `STANDALONE_OK`) hem de `FormalConjectures` tam paketinde (`lake build --wfail`, `8990/8990` is, `FC4_ALL_OK`) gerceklestirilmistir.

### 3.4 Bagimsiz Lean 4 Kanit Dosyalari ve Aksiyom Denetimi

- `/home/alp/agent-hub/projects/formal/OeisA211417CompleteProof.lean`: `2151` satir, `98123` bayt, SHA-256 `6557a48eee0e9cdddd5be2ecf1e03a48b73764880c23fd9e84f927b3695f6306`, `0 sorry`, `0` dolar sembolu.
- `/home/alp/agent-hub/projects/formal/OeisA211417SupercongruenceProof.lean`: `1146` satir, `51264` bayt, SHA-256 `a434e389f47cbd6e19212fd6345916bf812d1d07c0213c4c5dbe531f43a3507b`, `0 sorry`, `0` dolar sembolu.
- `#print axioms` ciktisi (`7/7` teoremin tamaminda): yalniz standart `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, `0 Lean.ofReduceBool`).

## 4. 4 OEIS Dosyasinin Birlesik Durum, Linter ve SHA-256 Matrisi

### 4.1 Dosya Bazli Son Durum (`/home/alp/workspace/worktrees/fc-oeis-4dosya-22teorem/`)

| Dosya Yolu | Satir | Bayt | Kanitlanan Teorem | Kalan `sorry` | Linter / `--wfail` | SHA-256 |
| --- | --- | --- | --- | --- | --- | --- |
| `FormalConjectures/OEIS/211420.lean` | 1872 | 80298 | `6 / 6` | `0` | Gecti (`0` uyari) | `ae4486cecbd8acd8234b69045aaa5983a83cda9d9231d30a7dc1de7063e4ada8` |
| `FormalConjectures/OEIS/237271.lean` | 1036 | 44128 | `7 / 7` | `0` | Gecti (`0` uyari) | `8d965e5a64f58e642a54fec73e0824798e0e4e031e1859617280ca8e4c446d84` |
| `FormalConjectures/OEIS/189286.lean` | 1030 | 50439 | `2 / 3` (`conjecture_1`, `conjecture_2`) | `1` (`conjecture_3`, satir `1028`) | Gecti (`0` uyari) | `8c1399b148f5323c6bd4c23bbb466da163362c9139e056f4168b81f4c7603f47` |
| `FormalConjectures/OEIS/211417.lean` | 2255 | 100851 | `7 / 7` (`supercongruence` dahil) | `0` | Gecti (`0` uyari) | `5ff1555bea3b3cf379e95e0ab8830d1f54c69f1f736ff1f72d4247099a4406eb` |
| **Toplam (4 Dosya)** | **6193** | **275716** | **`22 / 23`** | **`1`** | **`8990/8990` `FC4_ALL_OK`** | Birlesik yama: `b5152db2a92180ec5afe42f3b54dee3e7b23aa943d50d07411276c9ca5d82059` |

### 4.2 Yukari Akis (`origin/main` @ `4cd9f908`) ile Karsilastirma ve PR Stratejisi

`origin/main` uzerindeki mevcut durum ve `PROOFS.md` politikasi incelendiginde:

1. **`FormalConjectures/OEIS/189286.lean`**:
   - `conjecture_1` (`@[category research solved]`, `(a n).den = 1`) ve `conjecture_3` (`@[category research solved]`, `a n == 1 (mod 3)`) zaten Palomar kaydina ([PALOMAR-2026-11-22-000013](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-22-000013)) baglidir.
   - **`conjecture_2` (`@[category textbook, AMS 11]`, `a(n)^(1/n) -> 64`)** ise `origin/main` icinde **hicbir `formal_proof` baglantisi olmayan ve kanitsiz (`sorry`) duran tek teoremdir** ([arXiv:2605.22763](https://arxiv.org/abs/2605.22763), [arXiv:2608.11941](https://arxiv.org/abs/2608.11941), [OEIS A189286](https://oeis.org/A189286)). `PROOFS.md` uyarinca `@[category textbook]` teoremler dogrudan satirici kanit kabul etmektedir.
2. **`FormalConjectures/OEIS/211420.lean` ([OEIS A211420](https://oeis.org/A211420)), `237271.lean` ([OEIS A237271](https://oeis.org/A237271)), `211417.lean` ([OEIS A211417](https://oeis.org/A211417))**:
   - `237271.conjecture_3` zaten `origin/main` icinde `= conjecture_2 n` olarak tek satirda kanitlidir.
   - Geriye kalan `19` teorem (`211420` icinde `6`, `237271` icinde `6`, `211417` icinde `7`) `origin/main` icinde `@[category research solved]` olup Palomar-disi GitHub baglantilari nedeniyle `set_option linter.style.formal_proof_palomar false` ile linter bastirmasi kullanmaktadir.
   - **Onerilen Yukari Akis Yolu**:
     - **Adim A (Hemen Acilabilir PR)**: `OeisA189286.conjecture_2` (`@[category textbook]`) satirici ispatini tek ve ince bir PR olarak `google-deepmind/formal-conjectures` deposuna gondermek.
     - **Adim B (Palomar Kayit Yukseltmesi)**: `OeisA211417CompleteProof.lean` (`7/7` teorem, Apache-2.0, `0 sorry`) ile `211420` (`6/6`) ve `237271` (`7/7`) bagimsiz kanitlarimizi Palomar Registry uzerine kaydedip `19` adet `formal_proof_palomar false` bastirmasini resmi Palomar baglantilariyla degistirmek (yukari akis `4cd9f908` / `#9272` emsaliyle birebir uyumlu).
     - **Adim C (Tam Satirici Dal Yedegi)**: Calisma agaci `/home/alp/workspace/worktrees/fc-oeis-4dosya-22teorem/` ve birlesik yama `/home/alp/agent-hub/projects/patches/fc_oeis_4dosya_22teorem_unified.patch` (`22/23` satirici ispat, `8990/8990` `--wfail` temiz) hazir ve muhurlu tutulmustur.
