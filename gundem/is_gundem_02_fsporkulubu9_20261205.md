# IS-GUNDEM-02 Kapanis Raporu: 5 Gercek Upstream `@[category textbook]` Teoremi Icin `0 sorry` Lean 4 Ispati

- **Tarih**: `2026-12-05`
- **Hesap**: `fsporkulubu9@gmail.com`
- **Gorev Kodu**: `IS-GUNDEM-02` (Dalga-2: `formal-conjectures` icinde kolay `sorry` kapatma)
- **Derlenen Lean 4 Modulu**: `formal/FcIsGundem02Fsporkulubu9Batch20261205.lean` (`/home/alp/agent-hub/projects/formal/FcIsGundem02Fsporkulubu9Batch20261205.lean`)
- **Boyut / Satir**: `32,777` bayt / `753` satir
- **SHA-256**: `c00d1ea9e3da84afd3f785bff4fc498aebcae00cfaba6427aa8fd62d7a2de931`
- **Derleyici ve Denetim**: `leanprover/lean4:v4.33.1` (`-DwarningAsError=true`, `FAST5_EXIT=0`, `0` uyari, `0` hata, `0 sorryAx`, `0 decide` / `0 Lean.ofReduceBool`)
- **Kaynak Depo Durumu**: `/home/alp/workspace/matematik-hatti/fc-upstream/` yalniz salt-okunur taranmis (`0` degisiklik); secilen 5 teoremin tamami `origin/main` (`4cd9f908`) uzerinde de halen acik `sorry` durumunda olup hicbirinde `formal_proof` dis baglantisi bulunmamaktadir ve `211420, 237271, 211417, 189286, 21` dosyalarindan tamamen ayriktir.
- **Maliyet**: `0 USD` ek API maliyeti (`0` dolar sembolu).

## 1. Secilen ve Kapatilan 5 Gercek Upstream Teorem Matrisi

| # | Upstream Dosya ve Satir No | Tam Bildirim Adi (`namespace` + `theorem`) | Tanim Satirlari | Ispat Yontemi (`decide` kullanilmadi) |
| --- | --- | --- | --- | --- |
| 1 | `FormalConjectures/OEIS/193279.lean:62-65` | `OeisA193279.a_eq_self_of_perfect_of_even` | `a`: `37-38` | Oklid-Euler cift mukemmel sayi ayristirmasi (`n = 2^k * (2^(k+1) - 1)`), aralarinda asal bolen carpimi toplami ve ayrik ikili altkume toplamlariyla `n.properDivisors` altkume toplamlarinin tam olarak `Finset.range (n + 1)` oldugunun kaniti ([OEIS A193279](https://oeis.org/A193279)) |
| 2 | `FormalConjectures/Wikipedia/ProthPrime.lean:90-93` | `ProthPrime.proth_primality_criterion` | `IsProthNumber`: `45-46`, `IsProthPrime`: `49-50` | Proth asallik olcutu (1878): ileri yonde `(ZMod N)^x` devirsel grubunun ureteci uzerinden `g^((N-1)/2) = -1`; geri yonde en kucuk asal bolen `p = N.minFac` (`p^2 <= N`), `ZMod.castHom` indirgemesi ve `(ZMod p)^x` icinde `orderOf (b^k) = 2^n` mertebe bolunebilirliginden `2^n + 1 <= p` celiskisi ([OEIS A080076](https://oeis.org/A080076)) |
| 3 | `FormalConjectures/Wikipedia/MaximalPrimeGap.lean:85-88` | `MaximalPrimeGap.infinite_maximalPrimeGapIndex` | `IsMaximalPrimeGapIndex`: `49-50`, `primeGap`: `PrimeGap.lean:29` | `(B + 2)! + 2 .. (B + 2)! + B + 2` bilesik bloguyla `primeGap` dizisinin ustten sinirsizligi (`exists_primeGap_gt`) ve `Nat.find` en kucuk asim indisi uzerinden her `N` sonrasinda yeni rekor asal boslugu uretimi |
| 4 | `FormalConjectures/ErdosProblems/780.lean:60-65` | `Erdos780.erdos_780.variants.sharp` | Dogrudan imzada | Alon-Frankl-Lovasz Kneser hipergraf alt siniri: `[N]` kumesini `t - 1` adet `(k - 1)`-boyutlu engel blogu (`v.val / (k - 1)`) ve `k * r - 1` boyutlu kalan kuyruga ayirarak guvercin yuvasi (`Fintype.card_le_of_injective` ve `Finset.card_biUnion`) ile `k` ayrik tek-renkli `r`-kenarin imkansizligi ([Erdos #780](https://www.erdosproblems.com/780)) |
| 5 | `FormalConjectures/Wikipedia/SquarePacking.lean:154-157` | `SquarePacking.three_square_packing_in_circle_bound` | `Square`: `58-59`, `UnitSquare`: `64`, `Circle`: `72-73`, `Packing`: `84-91` | `R^2` uzerinde uc izometrik oteleme (`(-1, -13/16)`, `(0, -13/16)`, `(-1/2, 3/16)`) ile acik birim karelerin ikiye-iki ayrikligi ve `1^2 + (13/16)^2 = (1/2)^2 + (19/16)^2 = 425/256 = ((5 * sqrt 17) / 16)^2` cember siniri |

## 2. Dogrudan `#print axioms` Denetim Ciktisi

`leanprover/lean4:v4.33.1` (`-DwarningAsError=true`) altinda alinan birebir cekirdek ciktisi:

```text
'OeisA193279.a_eq_self_of_perfect_of_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProthPrime.proth_primality_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'MaximalPrimeGap.infinite_maximalPrimeGapIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos780.erdos_780.variants.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquarePacking.three_square_packing_in_circle_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
FAST5_EXIT=0
```

- **`sorryAx` Kontrolu**: `0 / 5` (`sorryAx` yok).
- **`decide` / `Lean.ofReduceBool` Kontrolu**: `0 / 5` (`decide` veya `native_decide` hic kullanilmadi; 5 ispatin tamami genel cebirsel, sayilar-teorik, kombinatoryal ve geometrik argumanlarla kapatildi).
- **Yukari Akis PR Uygunlugu**: Secilen 5 teoremin tamami `@[category textbook]` kategorisinde oldugundan `google-deepmind/formal-conjectures` `PROOFS.md` kurallari uyarinca dogrudan satirici PR olarak gonderilmeye hazirdir.
