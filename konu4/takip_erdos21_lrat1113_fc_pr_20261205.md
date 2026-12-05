# KONU-4 Erdos #21 (`f(5)=13`) 1113-Yorunge LRAT Koprusu ve FormalConjectures PR Denetim Raporu

- **Gorev Kodlari**: `TAKIP-ERDOS21-F5-13-LRAT1113-FC-PR-20261206` | `FLEX-202612050710-CBC3A8`
- **Konu / Tarih**: `KONU-4-ONCU-ARGE-VITRIN` | `2026-12-05`
- **Maliyet / Hijyen**: `0.0000 USD` | `chr(36) = 0`

## 1. Incelenen Dosya, Dizin ve Git Dallari Envanteri

| Bilesen | Tam Dosya / Dizin Yolu | Boyut (Bayt) | Satir | SHA-256 / Commit Hash | Durum Ozeti |
| :--- | :--- | ---: | ---: | :--- | :--- |
| LRAT Kopru Modulu | `/home/alp/agent-hub/projects/formal/Erdos21V17N4NineLratBridge.lean` | 170253 | 3334 | `80dd22453c7e54de44a1290c0872409f3e2e4de0ec8cf5c7724fe392cc3f0f52` | `0 sorry`, `0 native_decide`, `rupCheckSoundness` + kosullu `f(5)=13` koprusu |
| 1113 LRAT Manifesti | `/home/alp/agent-hub/projects/artifacts/erdos21_v17_n4_9_1113_lrat_manifest.json` | 778284 | 32362 | `da106ff06a7dd9d764e11242c681aed2518b975d4b5efb9ccfa1df5ec03bfc03` | `1113/1113` UNSAT (`drat-trim -U -L` + Python LRAT cekirdegi), `0` RAT |
| LRAT Uretici / Dogrulayici | `/home/alp/agent-hub/projects/tools/erdos21_v17_n4_9_lrat_certifier.py` | 45045 | 1167 | `b1bac5a4c1dfe8d1fc4d67c1ddca631ee2d5445f98c96340d8b2fd9048bde993` | C++17 V4 DFS + CaDiCaL 1.9.5 + cift cekirdek LRAT dogrulayici |
| LRAT Birim Testi | `/home/alp/agent-hub/projects/tests/test_erdos21_v17_n4_9_lrat_certifier.py` | 7711 | 168 | `b3ce6a6218157e0a19499cafa33e12b53870a00046eed8d24412929aa319c63e` | 4 birim testi (`OK`), `0 chr(36)` |
| Canli Ham LRAT Onbellegi | `/dev/shm/erdos21_1113_work/` (`0..1112.{cnf,drat,lrat,meta.json}`) | 30603097 (`.lrat`) | - | `a28ee3cdc5f9ec4d3850c47cfa6d226a15052508c1d32108f8d66a64f1484361` (birlesik zincir) | Ucucu (tmpfs, `119 MB` toplam); `1113/1113` `.lrat` dosyasi manifestle birebir eslesiyor |
| V4 Yorunge Onbellegi | `/dev/shm/orbits_1113.json` | 61939 | - | `d8ac5feee1afb6a8b014f88b9eca2304b828e9e4576c1c1e4bcdc5a07c88005f` | Kanonik yorunge dizisi ozeti: `0132874bd35e7d363b35ebafd4c1fab872bc0ebd9ab7636ecc0ebfb15f78cad7` |
| FC PR Worktree (`21.lean`) | `/home/alp/workspace/worktrees/fc-erdos-21-lower-palomar/FormalConjectures/ErdosProblems/21.lean` | 4847 | 106 | `ca1bb0481df69ec7f1a17c266570736f5444b1add1f068df4873daec09aae617` | Dal: `feat/erdos-21-lower-palomar-link`, HEAD `72bdbe70b2f1efdc44aaa38c0adb59ac1c44284c` (`origin/main` `4cd9f908559b43f5c381bd90efdee87d94377ad2` uzerine `+1/-61`) |
| FC Worktree `lakefile.toml` | `/home/alp/workspace/worktrees/fc-erdos-21-lower-palomar/lakefile.toml` | 2409 | 72 | `738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c` | `leanprover/lean4:v4.33.1`, `autoImplicit = false`, `relaxedAutoImplicit = false` |
| V19 Palomar `Challenge.lean` | `/home/alp/workspace/erdos21-v19-palomar/Challenge.lean` | 4728 | 105 | `5661074cac624f6f084ef74bdfd5372d6fba25e328beff25b7d2dd07f3ab16e9` | Upstream `21.lean` taban kopyasi (4 `sorry`) |
| V19 Palomar `Solution.lean` | `/home/alp/workspace/erdos21-v19-palomar/Solution.lean` | 31 | 1 | `789ae7c856d1ce0bd67a0589f9ce683b559a8ca2235d2af09248160a51a204f5` | `import Erdos21V19.V19Reduction` |
| V19 Palomar `V19Reduction.lean` | `/home/alp/workspace/erdos21-v19-palomar/Erdos21V19/V19Reduction.lean` | 259667 | 4891 | `1004fc0898256c4f275e1131c03baf6ae8144526e86ba8dab62f6d43a6bd1410` | `erdos_21.variants.lower` kanitli (satir 560-590), `f(1..4)` ve `|V|=19` (`6<=n4<=8`) daraltmasi; 3 `sorry` |
| V19 Palomar `lakefile.toml` | `/home/alp/workspace/erdos21-v19-palomar/lakefile.toml` | 347 | 19 | `f2588e4eb84a52b6d1ce2cdfe36dd1613ea1efafb8bd72cd2f71b71a90caba62` | `leanprover/lean4:v4.33.1` (`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`), git deposu degil |
| Alt Sinir Palomar Paketi | `/home/alp/workspace/erdos21-573-palomar/Erdos21And573/Erdos21Lower.lean` | 24246 | - | `2e4d4a37cf83012b887ad89048cf5c64422d0d212d0aad546de345b91e0291bd` | `comparator.json` (`fe861947a7977c334ef9b965083f2268bf5361f207b79b866e9ae1880fbc0356`) ile `nanoda` tanimli |
| `erdos-kucuk-degerler` Yayin Dali | `/home/alp/agent-hub/projects/github/erdos-kucuk-degerler` | - | - | `origin/feat/SAAT-fsporkulubu9-202612050220` = `1d1f805fe0764058250d52d3c9b8aef792959e56` | Yerel `main` = `80ce6f3b6230478ad1485d8d17bc0428401ecc60`, yerel `feat/SAAT-fsporkulubu9-202612050220` = `bdf5c1927687885001b572865e2e6dde4e7f3644` |

## 2. 1113 LRAT Sertifika Konumu, SHA-256 Manifesti ve `21.lean` Hedef Baglantisi

### 2.1 Sertifika Konumu ve Manifest Butunlugu (`hub_sandbox_python` Dogrulamali)
- **Kalici Manifest**: `/home/alp/agent-hub/projects/artifacts/erdos21_v17_n4_9_1113_lrat_manifest.json` (`778,284` bayt, SHA-256: `da106ff06a7dd9d764e11242c681aed2518b975d4b5efb9ccfa1df5ec03bfc03`, sema `erdos21.v17.n4_9.lrat_manifest.v1`).
- **Gecici Ham Dosya Dizini**: `/dev/shm/erdos21_1113_work/` icinde `0..1112` indisli `1,113` adet `.cnf`, `1,113` adet `.drat`, `1,113` adet `.lrat` (`30,603,097` bayt toplam) ve `1,113` adet `.meta.json` dosyasi mevcuttur (`119 MB` tmpfs). Canli disk kontrolunde `1,113 / 1,113` `.lrat` dosyasinin SHA-256 degerleri manifestteki `lrat_sha256` kayitlariyla eksiksiz eslesmistir.
- **`hub_sandbox_python` (`job_id=audit_lrat1113_manifest_v2_20261205`, `exit_code=0`) Dogrulama Bulgulari**:
  - `orbits_canonical_sha256`: `0132874bd35e7d363b35ebafd4c1fab872bc0ebd9ab7636ecc0ebfb15f78cad7` (`1,113` kanonik V4 sutun maskesi onikilisi yeniden hesaplanarak dogrulandi).
  - `aggregate_cnf_lrat_sha256`: `a28ee3cdc5f9ec4d3850c47cfa6d226a15052508c1d32108f8d66a64f1484361` (`0..1112` boyunca `orbit_index:cnf_sha256:lrat_sha256` zincirinden yeniden hesaplanarak dogrulandi).
  - Sinir kayitlari: Yorunge `0` (`cnf_sha256=80d5f496e07ec874375a122369ee2ec9a1a423c7172efccac286cdc6a27a1384`, `lrat_sha256=a95b1c3250f054730d0934fdc7b0e08ddca23928367aa37f696c71da86e7609b`, `empty_clause_id=5387`) ve Yorunge `1112` (`cnf_sha256=1881853f118fcfbb7fcd1c759fa580bf9f3cc56e1bbe0fb0468f5ba246eb5944`, `lrat_sha256=0e922670474c5182fd3fc2f7b0c3cd4159852dbf472854e02f6d785dd6dc5fc5`, `empty_clause_id=4667`).
  - Toplam istatistikler: `738` yorunge 0-CEGAR turunda, `375` yorunge 1-CEGAR turunda UNSAT (`0` SAT); toplam `5,028,786` CNF klozu, `1,657,993` DRAT satiri, `41,201` LRAT ekleme adimi, `31,842` LRAT silme adimi, `1,132,331` birim-yayilim ipucu, `0` RAT adimi (`1,113 / 1,113` hem `drat-trim -U -L` hem saf-Python LRAT cekirdegi ile onayli).

### 2.2 `Erdos21V17N4NineLratBridge.lean` -> `FormalConjectures/ErdosProblems/21.lean` Baglantisi
- **Hedef Ayrimi**:
  - `erdos_21.variants.lower` (`(8 / 3 : R) * n - 3 <= f n`, `21.lean` satir 92): `Erdos21V17N4NineLratBridge.lean` bu teoremi **hedeflemez**; bu genel alt sinir teoremi bilgisayarsiz olarak `/home/alp/workspace/erdos21-573-palomar/Erdos21And573/Erdos21Lower.lean` ve `/home/alp/workspace/erdos21-v19-palomar/Erdos21V19/V19Reduction.lean` (satir 560-590) icinde halihazirda kosulsuz (`0 sorry`) kanitlanmistir.
  - `erdos_21.variants.small_values` (`f 1 = 1 /\ f 2 = 3 /\ f 3 = 6 /\ f 4 = 9 /\ f 5 = 13`, `21.lean` satir 102): `Erdos21V17N4NineLratBridge.lean` dogrudan bu hedefe (`Erdos21.f 5 = 13` ve 5'li konjunksiyona) baglanir.
- **Tanimsal ve Mantiksal Kopru Mimarisi**:
  1. `namespace Erdos21` icinde `IsErdosLovaszFamily` ve `noncomputable def f` tanimlari `FormalConjectures/ErdosProblems/21.lean` (satir 52-59) ile birebir aynidir.
  2. `f_one`, `f_two`, `f_three`, `f_four`, `f_five_le` (`f 5 <= 13`, Barat-Wanless `B_1` 13-kenar tanigi) ve `f_five_ge_twelve` (`12 <= f 5`) teoremleri kosulsuz olarak kanitlanmistir.
  3. `card_twelve_five_master_profile_trichotomy` teoremi, `|F| = 12` olan varsayimsal her `IsErdosLovaszFamily 5 F` ailesini (`|V| >= 20`, `|V| in {15, 16}` ve `|V| = 17, n4 in {12, 13}` rejimlerini Mantel ve yerel asim teoremleriyle bilgisayarsiz eledikten sonra) uc ayrik rejime indirger: `IsV18OrV19Residual F`, `IsV17N4TenEleven F` veya `IsV17N4NineProfile F` (`(|V|, n4, n2, n3) = (17, 9, 0, 8)`).
  4. `rupCheckSoundness` teoremi, gomulu `checkRupLratUnsat F cert = true` dogrulayicisinin sesliligini (`¬ ∃ σ, Cnf.eval σ F = true`) kanitlar.
  5. `erdos21_f5_eq_13_conditional_on_1113_lrat` teoremi, (i) `R_v18_v19` + `h_v18_v19_unsat`, (ii) `R_v17_10_11` + `h_v17_10_11_zero` ve (iii) `(cert1113 : V17N4Nine1113LratCertificate)` parametreleri verildiginde `f 5 = 13 /\ (f 1 = 1 /\ f 2 = 3 /\ f 3 = 6 /\ f 4 = 9 /\ f 5 = 13)` sonucunu uretir.
  6. **Acik Kalan Kopru Adimi**: `Erdos21V17N4NineLratBridge.lean` icinde bu 3 yapi (`cert1113` somut 1,113 CNF+LRAT verisi ve `encoding_complete` simetri kirma tamlik kaniti, `R_v17_10_11` ve `R_v18_v19`) henuz kapali Lean terimleri olarak orneklenmemistir (hipotez/parametre olarak alinmaktadir). `FormalConjectures` Palomar kurallari (`PROOFS.md` ve `FormalConjecturesUtil/Attributes/Basic.lean`) geregi `erdos_21.variants.small_values` teoremine `@[formal_proof using lean4 at ...]` etiketi eklenebilmesi icin teorem imzasinda ek hipotez bulunmayan kosulsuz kanit gerekmektedir.

## 3. Linter ve Hijyen Denetimi (`sorry`, `chr(36)`, `autoImplicit`, `formal_proof`)

| Hedef Dosya | `sorry` Sayisi | `chr(36)` Sayisi | `autoImplicit` Durumu | `formal_proof` Durumu | Denetim Karari |
| :--- | ---: | ---: | :--- | :--- | :--- |
| `formal/Erdos21V17N4NineLratBridge.lean` | 0 | 0 | **EKSIK** (`set_option autoImplicit false` yok) | 0 (`@[category]` / `@[formal_proof]` yok) | Aksiyomlar temiz (`[propext, Classical.choice, Quot.sound]`); FC/Palomar tasimasinda `set_option autoImplicit false` eklenmeli |
| `fc-erdos-21-lower-palomar/.../21.lean` | 4 (satir 87, 93, 99, 104) | 72 (yalniz upstream LaTeX docstring; kodda 0, `72bdbe70` diff'inde 0) | `lakefile.toml` satir 21-22: `autoImplicit = false`, `relaxedAutoImplicit = false` | Satir 61 (`formal_proof_palomar false`), satir 84 (`erdos_21` -> `plby/lean-proofs`), satir 90 (`erdos_21.variants.lower` -> **TASLAK `PENDING-PALOMAR-REGISTRATION-ERDOS21-LOWER`**) | **PR ENGELI**: `PENDING-PALOMAR-REGISTRATION-ERDOS21-LOWER` yer tutucusu gercek Palomar ID ile degistirilmeden push/PR yapilamaz; 4 adet `by sorry` ise `FormalProofLinter` geregi zorunludur |
| `erdos21-v19-palomar/Erdos21V19/V19Reduction.lean` | 3 (satir 556, 596, 601; `lower` satir 560'ta `0 sorry`) | 72 (yalniz upstream LaTeX docstring; kodda 0) | **EKSIK** (`lakefile.toml` ve `.lean` icinde `autoImplicit = false` yok) | 2 (satir 530, 553; yalniz `erdos_21` uzerinde) | `lakefile.toml` icine `autoImplicit = false`, `relaxedAutoImplicit = false` ve `comparator.json` eklenmeli |

## 4. Bir Sonraki Somut PR Entegrasyon Adimlari

1. **Adim 1 — `erdos_21.variants.lower` Icin Hemen Uygulanabilir Palomar + Upstream PR Hatti (Oncelik 1)**:
   - `/home/alp/workspace/erdos21-573-palomar` icindeki kosulsuz `Erdos21Lower.lean` (`sha256=2e4d4a37cf83012b887ad89048cf5c64422d0d212d0aad546de345b91e0291bd`) kanitini `leanprover/lean4:v4.33.1`, `autoImplicit = false`, `relaxedAutoImplicit = false` ve guncel `origin/main` (`4cd9f908559b43f5c381bd90efdee87d94377ad2`) `Challenge.lean` (`21.lean`) ile tekil bir GitHub deposuna cikartip `comparator.json` (`enable_nanoda: true`, `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`) dogrulamasindan gecirerek `palomar-registry.org` kaydini tamamla ve gercek `PALOMAR-YYYY-MM-DD-NNNNNN` kimligini al.
   - `/home/alp/workspace/worktrees/fc-erdos-21-lower-palomar` dalini (`feat/erdos-21-lower-palomar-link`, su an 61 commit geride) `origin/main` uzerine rebase et; `FormalConjectures/ErdosProblems/21.lean` satir 91'deki `PENDING-PALOMAR-REGISTRATION-ERDOS21-LOWER` dizgesini gercek Palomar ID ile guncelle (`:= by sorry` govdesini `FormalProofLinter` kurali geregi koru), `lake build FormalConjectures.ErdosProblems.21` derlemesini dogrula ve PR kuyruk disiplini uygun oldugunda `+2/-1` satirlik temiz PR'i ac.
2. **Adim 2 — `f(5) = 13` / `erdos_21.variants.small_values` Tam Kapanis ve Ikinci Palomar Paketi (Oncelik 2)**:
   - `/dev/shm/erdos21_1113_work/` (`30,603,097` bayt `.lrat`) ve `/dev/shm/orbits_1113.json` gecici (tmpfs) dosyalarini kalici `/home/alp/agent-hub/projects/artifacts/` altina arsivle.
   - `Erdos21V17N4NineLratBridge.lean` dosyasina `set_option autoImplicit false` ekle; `(17, 9, 0, 8)` icin `1,113` `(Cnf x List LratStep)` sertifikasini parcali Lean 4 veri modullerine (`native_decide` kullanmadan cekirdek `decide`/`rfl` ile) gomup V4 kanonik matris simetri-kirma tamlik lemmasi (`encoding_complete`) ile `cert1113 : V17N4Nine1113LratCertificate` terimini somutlastir.
   - Ayni cercevede `|V| = 17, n4 in {10, 11}` (`R_v17_10_11`) ve `Erdos21V18V19CoreCertificate.lean` + `V19Reduction.lean` sonrasinda kalan `|V| = 19, n4 in {6, 7}` ile `|V| = 18, n4 in {6, 7, 8, 9}` alt profillerini (`R_v18_v19`) kapatarak kosulsuz `Erdos21.erdos_21.variants.small_values` kanitini ikinci bir Palomar kaydiyla `21.lean` satir 102'ye bagla.
