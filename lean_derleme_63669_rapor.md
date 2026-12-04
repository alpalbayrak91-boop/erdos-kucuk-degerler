# EYLEM-63669 Izole Tek-Is-Parcacigi Lean 4 Kurtarma ve Katman Raporu

- **Paket / Eylem / Hesap:** `STRAT-37F4894941` | `EYLEM-63669` (tekrar=2) | `alpeinstein2018`
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Maliyet:** `0.0000 USD` (ek ucretli API veya bulut harcamasi yapilmadi)
- **Toolchain:** `leanprover/lean4:v4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6)` + Pure-Init `leanprover/lean4:v4.36.0`
- **Kaynak Depo Tabani:** `erdos-kucuk-degerler` @ `2fe4ca13cb4d6fedb448918223877afcf8bb7992` | `formal-conjectures` @ `c22ce12c128053a0548b1a80a200344bdedb17a0`
- **Izole Calisma Alani:** `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941`

## 1. Konak Kaynak Tuketimi, PID Denetimi ve Hardlink Zinciri (Adim 1)

Derleme oncesinde `alp-bulut` konaginda canli `/proc/loadavg`, `/proc/meminfo`, `/proc/swaps`, `/proc/*/status` ve dosya sistemi `st_nlink` taramasi yapildi:

- **Yuk Ortalamasi (`18:01:58` yerel / `15:01:58Z`):** `13.90, 14.38, 15.65` (onceki `44-68` doygunluk rejiminden normallesmis durumda; izole kosu baslangici `33.9, 32.46, 30.51` -> bitisi `22.77, 30.66, 32.04`).
- **RAM ve Swap Kullanimi:** Toplam RAM `62.80 GiB` (`67,436,257,280` B), kullanilabilir RAM `30.51 GiB` (`32,758,358,016` B). Toplam Swap `16.00 GiB` (`17,179,860,992` B), kullanilan `10.78 GiB` (`11,577,249,792` B):
  - `/dev/zram0` (partition, oncelik `100`): `8,339,932 KiB / 8,388,604 KiB` (`7.95 GiB / 8.00 GiB`, `%99.4` dolu).
  - `/swapfile` (file, oncelik `10`): `2,965,976 KiB / 8,388,604 KiB` (`2.83 GiB / 8.00 GiB`, `%35.4` dolu).
- **En Yuksek Swap Tuketen Canli PID'ler (`VmSwap`):**
  1. `PID 2432324` (`language_server`): `VmSwap = 721.6 MiB`, `VmRSS = 4552.3 MiB`
  2. `PID 281508` (`python`): `VmSwap = 420.7 MiB`, `VmRSS = 507.3 MiB`
  3. `PID 1094622` (`chrome`): `VmSwap = 313.7 MiB`, `VmRSS = 425.6 MiB`
  4. `PID 1371776` (`chrome-devtools`): `VmSwap = 239.7 MiB`, `VmRSS = 54.4 MiB`
  5. `PID 355231` (`chrome`): `VmSwap = 235.7 MiB`, `VmRSS = 359.7 MiB`
- **PID 1636776 ve Hardlink Zinciri Bulgusu:**
  - `PID 1636776` (`hardlink --maximize`, `2026-12-03T14:25:59Z` kaydinda paralel `fc-erdos-272-albayrak` `lake` iscileriyle cakisarak 15 GiB swap ve 44-68 yuk olusturan surec) canli kontrolde **calismiyor (`NOT_RUNNING`)** ve aktif baska `hardlink` sureci **bulunmuyor (`active_hardlink_procs = []`)**.
  - Inode (`st_nlink > 1`) denetimi: `~/.elan/toolchains` altinda **35,747** hardlinkli dosya (`nlink=2: 35,736`, `nlink=4: 4`, `nlink=6: 7`, ornek `leantar` inode `437781`), `~/workspace/gecici` altinda **3,308** hardlinkli dosya (`nlink <= 11`); buna karsilik `~/.gemini/antigravity/scratch/formal-conjectures/.lake` (`146,084` dosya), `fc-erdos-272-albayrak/.lake` (`4,516` dosya) ve `~/.cache/mathlib` (`26,740` dosya) altinda `nlink > 1` dosya sayisi **0** olarak dogrulandi.

## 2. Izole Calisma Alani, Tek Is Parcacigi ve Katman Cikti Kayitlari (Adim 2)

Paylasimli `.lake` agacina yazma yapmadan ve `cp -al` hardlink olusturmadan `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941` altinda tam izole dizin duzeni kuruldu:

- **Ayri Onbellek Dizinleri:** `XDG_CACHE_HOME=.../cache/xdg`, `LAKE_CACHE_DIR=.../cache/lake`, `TMPDIR=.../cache/tmp`
- **Ayri Derleme Dizini ve `LEAN_PATH` Katmanlama:** `.../build/lib/lean` dizini `LEAN_PATH` basina yerlestirildi; tum kaynak ve `.olean` dosyalari `st_nlink = 1` ile uretildi.
- **Es-Zamanlilik Kisitlari:** `lean -j 1`, `OMP_NUM_THREADS=1`, `RAYON_NUM_THREADS=1`, `systemd-run --user --slice=alplab-agir.slice -p CPUQuota=100% -p MemoryMax=9G -p IOSchedulingClass=best-effort -p IOSchedulingPriority=6`.
- **QD=16 Sayfa Onbellegi Isitma Operatoru (`prefetch_olean_page_cache`):** `9,040` adet `.olean` dosyasi (`1,820.15 MiB`) `8.8557` saniyede OS sayfa onbellegine isitilarak tek is parcacikli `lean -j 1` surecinin soguk disk okuma suresi `464.007` saniyeden (`L1`) `54.931` saniyeye (`L2`) indirildi.

| Katman | Hedef Dosya | Cikis | Sure (s) | Tepe RSS (MiB) | Swap Delta (MiB) | `.olean` Boyut (B) | `.olean` SHA-256 |
|---|---|---:|---:|---:|---:|---:|---|
| `L0_272_strict_wae` | `272.lean` | `1` | `65.602` | `3679.41` | `20.76` | - | - |
| `L0_272` | `272.lean` | `0` | `36.169` | `3686.54` | `-4.43` | 29432 | `805bd099547d5fe4e92e9a1d0e9caed31defe3c066e712ff2bf720d80149f950` |
| `L1` | `Erdos272NonStarredConstruction.lean` | `0` | `464.007` | `6656.84` | `58.1` | 347328 | `aab7e297a6c1d785a7fbe1dbb8ec52ddd6b85dabd8862adb5347bf4ea4fc45fc` |
| `L2` | `Erdos272LowerBoundThirteen.lean` | `0` | `54.931` | `6898.0` | `26.73` | 771936 | `c95ad57809da13bb99b0f90fb8c9faf74ceab3b6ec3d5dbe126afc039d0b2003` |
| `L3_legacy_strict_wae` | `E272_L3_DegreeTheorem_legacy.lean` | `1` | `600.989` | `7231.25` | `-366.04` | - | - |
| `L3_canonical` | `Erdos272DegreeTheorem.lean` | `0` | `520.773` | `7546.32` | `-1883.24` | 9872296 | `a6706a9c2a5cd3968e0242b99346326bda36cf30ff706be9e42b762899fe09a5` |
| `L1_trust0_probe` | `Erdos272NonStarredConstruction.lean` | `0` | `74.275` | `6787.51` | `-1.25` | 347328 | `aab7e297a6c1d785a7fbe1dbb8ec52ddd6b85dabd8862adb5347bf4ea4fc45fc` |
| `L6` | `Erdos272L6Witness17Card134.lean` | `0` | `46.962` | `7146.24` | `8.18` | 959008 | `975e6ea4201b338c81cc48982e356790383a95c547f3cd216b26165a6e6bbaf7` |
| `L4` | `Erdos272L4SharpDegreeTheorem.lean` | `0` | `349.2` | `7444.42` | `1156.21` | 10403240 | `42800a302447bb8aeb9d4940db5f30e3031a984c4ee6053601d09c5e2537f719` |

### Basarili `.olean` Dosya Yollari, Aksiyomlar ve `decide` Kapsami

- **`L0_272`:**
  - `.olean` yolu: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/build/lib/lean/FormalConjectures/ErdosProblems/272.olean` (`29432` B, `nlink=1`, `sha256=805bd099547d5fe4e92e9a1d0e9caed31defe3c066e712ff2bf720d80149f950`)
  - Katman kayit dosyasi: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/seals/seal_L0_272.json` (log `sha256=bc64770d3891213088ba8e5327668802643855207070d92a326328ffc05f5aa8`)
  - Aksiyom ciktisi: `ust-akis sani tanimi (`#print axioms` satiri yok)`
  - `decide` kapsami: Upstream problem statement stub (defines IsArithInterSet and maxArithInterCard).
- **`L1`:**
  - `.olean` yolu: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/build/lib/lean/Erdos272NonStarredConstruction.olean` (`347328` B, `nlink=1`, `sha256=aab7e297a6c1d785a7fbe1dbb8ec52ddd6b85dabd8862adb5347bf4ea4fc45fc`)
  - Katman kayit dosyasi: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/seals/seal_L1.json` (log `sha256=e7df70e606a2b2fedc884c64cca516627efbd898d9f40c7baff70ace4599d25e`)
  - Aksiyom ciktisi: `'Erdos272.exists_nonStarred_card_choose_two_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `decide` kapsami: decide kullanilmaz; tum N >= 3 icin evrensel yapisal insa.
- **`L2`:**
  - `.olean` yolu: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/build/lib/lean/Erdos272LowerBoundThirteen.olean` (`771936` B, `nlink=1`, `sha256=c95ad57809da13bb99b0f90fb8c9faf74ceab3b6ec3d5dbe126afc039d0b2003`)
  - Katman kayit dosyasi: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/seals/seal_L2.json` (log `sha256=144f0a5b4bf04a7797a28e453de25d31362ea09559c56e262b9797b5b39b55b8`)
  - Aksiyom ciktisi: `'Erdos272.eighty_two_le_maxArithInterCard_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `decide` kapsami: N = 13 uzerinde 82 alt kumeli acik tanik ailesinin ikili kesisim kontrolu decide ile yapilir; maxArithInterCard 13 koprusu yapisaldir.
- **`L3_canonical`:**
  - `.olean` yolu: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/build/lib/lean/Erdos272DegreeTheorem.olean` (`9872296` B, `nlink=1`, `sha256=a6706a9c2a5cd3968e0242b99346326bda36cf30ff706be9e42b762899fe09a5`)
  - Katman kayit dosyasi: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/seals/seal_L3_canonical.json` (log `sha256=4640695e336ee24978574d7ab3412a295a49fb0178559e47c63015e96e3794ed`)
  - Aksiyom ciktisi: `'Erdos272.card_le_choose_two_of_avoider' depends on axioms: [propext, Classical.choice, Quot.sound]; 'Erdos272.card_filter_mem_le_choose_two' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `decide` kapsami: Yang Lemma 3.3 sonlu totient taban araligi M in [2, 120] ve kucuk sabit fark kumeleri decide ile kontrol edilir; M >= 121 teleskopik kuyrugu ve tum N icin derece ust siniri yapisaldir.
- **`L1_trust0_probe`:**
  - `.olean` yolu: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/build/lib/lean/Erdos272NonStarredConstruction_trust0.olean` (`347328` B, `nlink=1`, `sha256=aab7e297a6c1d785a7fbe1dbb8ec52ddd6b85dabd8862adb5347bf4ea4fc45fc`)
  - Katman kayit dosyasi: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/seals/seal_L1_trust0_probe.json` (log `sha256=e7df70e606a2b2fedc884c64cca516627efbd898d9f40c7baff70ace4599d25e`)
  - Aksiyom ciktisi: `'Erdos272.exists_nonStarred_card_choose_two_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `decide` kapsami: --trust=0 RSS karsilastirma deneyi (8690 Mathlib modulunun yeniden acilmasi nedeniyle ~6.7 GiB RSS sicramasini olcer).
- **`L6`:**
  - `.olean` yolu: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/build/lib/lean/Erdos272L6Witness17Card134.olean` (`959008` B, `nlink=1`, `sha256=975e6ea4201b338c81cc48982e356790383a95c547f3cd216b26165a6e6bbaf7`)
  - Katman kayit dosyasi: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/seals/seal_L6.json` (log `sha256=b8c9aefe8b3b72e44da5841ff2f8880911ae487789d4e0f97ae2a78e890700b1`)
  - Aksiyom ciktisi: `'Erdos272.exists_avoider_family_17_9_card_134' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `decide` kapsami: Somut N = 17, z = 9, Q = {2,3,4,5,6,8,11,12,14,15,16,17} (C = {1,-2,4,-8}) icin 134 uyeli tanik listesinin benzersizligi, [1,17] sinirlari, 9 icerimi, Q ile AP kesisimi ve C(134,2) = 8911 ikili kesisiminin AP ozelligi decide ile (native_decide olmadan) dogrulanir; Finset koprusu yapisaldir.
- **`L4`:**
  - `.olean` yolu: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/build/lib/lean/Erdos272L4SharpDegreeTheorem.olean` (`10403240` B, `nlink=1`, `sha256=42800a302447bb8aeb9d4940db5f30e3031a984c4ee6053601d09c5e2537f719`)
  - Katman kayit dosyasi: `~/dunyalab/proofgate/isolated_63669_STRAT-37F4894941/seals/seal_L4.json` (log `sha256=410ec8f76fa1e2bdcc856fce3ee8bf4628a03294275b886aedc571d5399249c0`)
  - Aksiyom ciktisi: `'Erdos272.card_le_choose_two_sub_one_of_avoider_ne_erase' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `decide` kapsami: Yang Lemma 3.3 sonlu totient taban araligi M in [2, 120] (checkPhiSteps_120) ve kucuk sabit fark kumeleri decide ile kontrol edilir; M >= 121 teleskopik kuyrugu ve Q != [N] \ {z} altinda tum N, z icin G.card <= N.choose 2 - 1 keskin derece teoremi evrensel ve yapisaldir.

## 3. Basarisiz Denemeler Icin Kok Neden Analizi ve Somut Parametre Onerileri (Adim 3)

1. **`L0_272_strict_wae` (`EXIT=1`, Kategori: `UPSTREAM_SORRY_STUB_WAE`):**
   - **Kok Neden (Ust-Akis Sablon Kodu):** `FormalConjectures/ErdosProblems/272.lean` acik problem tanim dosyasi oldugu icin 5 adet kanitsiz sablon bildirimi barindirir; `-DwarningAsError=true` bayragi bu uyarilari derleme hatasina cevirir.
   - **Somut Parametre Cozumu:** Ust-akis tanim modulu `L0_272` icin `-DwarningAsError=false` kullanildi (`EXIT=0`); ispat katmanlari `L1`, `L2` ve `L3_canonical` icin `-DwarningAsError=true` zorunlu tutuldu.
2. **`L3_legacy_strict_wae` (`formal/E272_L3_DegreeTheorem.lean`, `EXIT=1`, Kategori: `LINTER_DEAD_TACTIC_WAE`):**
   - **Kok Neden (Linter / Olu Taktik Dali):** Depo kokundeki eski `formal/E272_L3_DegreeTheorem.lean` dosyasinin `1515:48` satirinda ulasilamayan/etkisiz taktik dali (`linter.unreachableTactic` / `linter.unusedTactic`) bulundugundan siki `-DwarningAsError=true` kapisinda `EXIT=1` ile reddedildi.
   - **Somut Parametre ve Kaynak Cozumu:** `formal/erdos272/Erdos272DegreeTheorem.lean` kanonik surumu ayni izole ortamda `-j 1 -DwarningAsError=true` ile `EXIT=0` ve sifir uyariyla derlenerek `Erdos272DegreeTheorem.olean` uretildi.
3. **Bellek, Swap ve Disk G/C Bogulmasi Kok Nedenleri (Konak Seviyesi):**
   - **Bellek / Cgroup Tavani:** `import Mathlib` (`8,690` modul) tek is parcaciginda bile `7231.25 MiB` (~`7.1-7.6 GiB`) tepe RSS gerektirir. `L1` standart kipte `6656.84 MiB` (`464.007s`), `--trust=0` kipinde `6787.51 MiB` (`74.275s`) tepe RSS tuketti. Onceki denemelerdeki `MemoryMax=6G` (`6,144 MiB`) siniri, tek iscide dahi ~`1.1-1.5 GiB` bellegin swap'a tasmasina; 6-8 paralel `lake` iscisi ise `42-56 GiB` talep olusturarak `15 GiB` swap alaninin tamamen dolmasina yol acar.
   - **Disk / BFQ `idle` Acligi:** Ilk `agir-kos` denemesinde (`PID 1237710`) `IOSchedulingClass=idle` ve `QD=1` sayfa hatasi okumasi, arka plandaki PostgreSQL/Chrome disk yazmalari karsisinda `%3.9` CPU seviyesinde boguldu (`176` saniyede yalniz `2,150 MiB` okuma).
   - **Somut Yeniden Deneme Parametreleri:** `MemoryMax=9G`, `CPUQuota=100%`, `IOSchedulingClass=best-effort`, `IOSchedulingPriority=6`, `lean -j 1 -R <izole_ws> -o <olean_yolu>`, derleme oncesi `prefetch_olean_page_cache(..., max_workers=16)` ve `active_hardlink_procs == []` on-kosul kapisi (`tools/eylem_63669_izole_lean_kurtarma.py`).

## 4. Pure-Init Lean 4.36.0 Kabul Kapisi Dogrulamasi

- `formal/Erdos272IsolatedBuildAdmissionSoundness.lean`: `leanprover/lean4:v4.36.0` altinda `lean --trust=0 -DwarningAsError=true -Dlinter.all=true` ile `EXIT=0` derlendi (`single_worker_zero_swap_spill`, `parallel_workers_positive_swap_spill`, `cgroup_cap_below_rss_forces_spill`, `cgroup_cap_above_rss_zero_spill`, `sequential_three_layer_peak_le_sum`, `fresh_isolated_copy_unaliased`; `Classical.choice` ve `decide` kullanilmaz).

## 5. PAKET-E63669-L4L6-ISO-BUILD-20261205: L4 ve L6 Izole Derlemesi ve formal/erdos272/ Senkronizasyonu

- **Paket / Ust Paket / Maliyet:** `PAKET-E63669-L4L6-ISO-BUILD-20261205` (`STRAT-37F4894941`) | `KONU-4-ONCU-ARGE-VITRIN` | `alpeinstein2018` | `0.0000 USD`.
- **Canli Kabul Kapisi ve QD=16 Onbellek Isitma:** Derleme baslangicinda `37952.6 MiB` kullanilabilir RAM, `18.18` 1-dk konak yuku ve `active_hardlink_pids = []` ile `ADMITTED_SINGLE_WORKER_ZERO_SWAP_SPILL` onayi alindi; `11,530` adet `.olean` dosyasi (`2,168.44 MiB`) `QD=16` ile `7.2713` saniyede OS sayfa onbellegine isitildi.
- **`L6` (`formal/Erdos272L6Witness17Card134.lean`, Kaynak `sha256=b4d406b6c1cb74df457f1345df3b5e8142e5d4ef400306d42fdad4f7f33b81b1`, `14,631` B):** `lean -j 1 -DwarningAsError=true` altinda `EXIT=0`, `46.962` sn, `7146.24 MiB` tepe RSS ile derlendi; `.olean` `sha256=975e6ea4201b338c81cc48982e356790383a95c547f3cd216b26165a6e6bbaf7` (`959,008` B, `nlink=1`). Bagimsiz Python denetimi (`verify_erdos272_l6_witness_source`) `134 = C(17,2) - 2` alt kumenin tamaminda `z = 9`, `Q` ile bos olmayan AP kesisimi ve `C(134,2) = 8,911` ikili AP kesisimini (`|S|=2: 12`, `|S|=3: 111`, `|S|=4: 8`, `|S|=5: 3`) dogruladi.
- **`L4` (`formal/Erdos272L4SharpDegreeTheorem.lean`, Kaynak `sha256=147dddb096d70b2f745e53edee414683e318fcb07ccfebf362ced9ca6c3e0ec7`, `139,399` B):** `lean -j 1 -DwarningAsError=true` altinda `EXIT=0`, `349.2` sn, `7444.42 MiB` tepe RSS ile derlendi; `.olean` `sha256=42800a302447bb8aeb9d4940db5f30e3031a984c4ee6053601d09c5e2537f719` (`10,403,240` B, `nlink=1`). Bagimsiz kucuk-N tam taramasi (`verify_erdos272_l4_sharp_small_n(6)`) `N = 3..6` uzerindeki `298` `(z, Q)` ciftinin tamaminda `max |G| <= C(N,2) - 1` (`N=3: 2`, `N=4: 5`, `N=5: 9`, `N=6: 14`, `74` keskin esitlik tanigi) sinirini dogruladi.
- **`formal/erdos272/` Senkronizasyonu ve Pure-Init Genisletmesi:** `sync_verified_layer_to_dir` kapisi ile her iki katman `st_nlink=1` ve birebir SHA-256 esitligiyle `formal/erdos272/Erdos272L4SharpDegreeTheorem.lean` ve `formal/erdos272/Erdos272L6Witness17Card134.lean` yollarina senkronlandi; `formal/erdos272/README.md` 5 katmanin `.lean` ve `.olean` SHA-256 kayitlariyla guncellendi. `formal/Erdos272IsolatedBuildAdmissionSoundness.lean` modulu `sequential_five_layer_peak_bounded`, `sequential_five_layer_peak_le_sum`, `layer_sync_admitted_sound`, `l4_good_pair_strict_deficit` ve `l6_witness_17_partition_identity` teoremleriyle genisletilerek `leanprover/lean4:v4.36.0` `--trust=0 -DwarningAsError=true -Dlinter.all=true` altinda `EXIT=0` ile dogrulandi.
