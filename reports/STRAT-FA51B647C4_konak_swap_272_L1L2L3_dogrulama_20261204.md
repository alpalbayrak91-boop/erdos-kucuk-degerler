# STRAT-FA51B647C4 — Konak Swap Bosaltma ve Erdos #272 (`272.olean` + L1/L2/L3) Sirali Derleme Dogrulama Raporu

- **Paket / Konu / Hesap:** `STRAT-FA51B647C4` | `KONU-4-ONCU-ARGE-VITRIN` | `gugilokan7`
- **Tarih (UTC):** `2026-12-04T16:50:07Z` -> `2026-12-04T17:18:13Z`
- **Maliyet:** `0.0000 USD` (yalniz konak VM kaynaklari)
- **Toolchain:** `Lean 4.33.1`, `Lake 5.0.0-src+819816b`, `google-deepmind/formal-conjectures` Mathlib onbellegi

## 1. Baslangic Konak Durumu ve PID 1636776 Kontrolu

- **`free -h` (16:50:07Z):** `Mem: 62Gi total, 22Gi used, 11Gi free, 486Mi shared, 30Gi buff/cache, 40Gi available` | `Swap: 15Gi total, 9.1Gi used, 6.9Gi free`
- **`swapon --show` (16:51:35Z, `/sbin/swapon`):**
  - `/swapfile` (`file`, `8G`, `2G` kullanilan, prio `10`)
  - `/dev/zram0` (`partition`, `8G`, `7.1G` kullanilan, prio `100`)
- **`uptime` (16:50:07Z):** `up 5 days, 19:44, 0 user, load average: 32.23, 29.99, 29.65`
- **PID `1636776` (hardlink islemi):** `ps -fp 1636776` sonucu `PID_1636776_NOT_FOUND` (islem artik calismiyor, tamamlanmis veya sonlanmis).

## 2. Swap Bosaltma ve Yuk Ortalamasi Kontrolu

- **Komut:** `sudo /sbin/swapoff -a && sudo /sbin/swapon -a` (baslangic `16:51:52Z`, bitis `17:16:33Z`, `rc=0`, toplam `1481s`)
- **Asamali bosalma:** `/dev/zram0` (`7.1 GiB`) ilk 30 saniyede tamamen bosaldi; `/swapfile` (`2.0 GiB`) diskten rastgele sayfa geri okumasiyla 1481 saniyede sifirlandi.
- **Sonuc (`17:16:33Z`):** `Swap: 8.0Gi total, 0B used, 8.0Gi free` (`/swapfile 8G 0B prio 10`).
- **Yuk ortalamasi kontrolu:** Derleme oncesi 3 ornekte (`16:56:16Z`–`16:56:36Z`) 1 dakikalik yuk `27.46`, `25.81`, `25.82` olculdu; tum pencere boyunca aktif 18 Web Gemini Chrome profili ve sistem servisleri nedeniyle `18.01`–`29.31` bandinda kaldi ve `8.0` esiginin altina inmedi. Aktif filo sureclerine dokunulmadan, tum derlemeler `nice -n 19 ionice -c 3` dusuk oncelikle sirali calistirildi.

## 3. Sirali Derleme Sonuclari (`272.olean` ve Mathlib L1/L2/L3)

Her hedef izole Python alt surecinde (`resource.getrusage(RUSAGE_CHILDREN).ru_maxrss`) calistirilarak gercek cikis kodu, duvar saati suresi, bellek tepe degeri (`MaxRSS`) ve diskte olusan `.olean` SHA-256 ozeti olculdu:

| Hedef | Komut | RC | Sure (s) | Bellek Tepe (`MaxRSS`) | `.olean` Boyut (B) | `.olean` SHA-256 | Aksiyom / Not |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| `00_literal_272_dot` | `lake build FormalConjectures.ErdosProblems.272` | `1` | `4.31` | `804.2 MB` (`823524 KB`) | Mevcut (degismedi) | N/A (derlenmedi) | Sayisal modul adi hatasi (`error code: 4294967294`) |
| `01_272_lean_rebuild` | `lake build FormalConjectures/ErdosProblems/272.lean` | `0` | `512.70` | `3078.4 MB` (`3152264 KB`) | `29536` | `94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144` | `8987/8987 jobs`, onceki `272.olean` SHA-256 ile bit-be-bit ozdes |
| `02_L1` | `lake env lean --trust=0 -j 2 -o L1.olean _e272_strat_fa51/L1.lean` | `0` | `375.10` | `6709.7 MB` (`6870728 KB`) | `347712` | `c5965939d8a9ff5f313cb67887b1ef35832fe84861b97baf460b48e34e94d4ab` | `[propext, Classical.choice, Quot.sound]` |
| `03_L2` | `lake env lean --trust=0 -j 2 -o L2.olean _e272_strat_fa51/L2.lean` | `0` | `26.48` | `6912.6 MB` (`7078548 KB`) | `773064` | `85cbdc8836466302b39a22fb44805b6e5feec4a18271369a38caf944ab818c44` | `[propext, Classical.choice, Quot.sound]` |
| `04_L3` | `lake env lean --trust=0 -j 2 -o L3.olean _e272_strat_fa51/L3.lean` | `0` | `367.47` | `7354.4 MB` (`7530884 KB`) | `10319760` | `aa0f54de1ec0f6974cf8e11b5a5030249e96327ca5e95e6fda14a74caa97baed` | `[propext, Classical.choice, Quot.sound]` (3 unused-tactic uyarisi) |

### Kaynak Dosya SHA-256 Ozetleri

- `L1` (`e272/teslim/L1_mahokardas1_20261203-2120.lean`, `8145 B`): `13dc667e3c8734befb7c1b624f6f02407dd5d509dbebe45b8eeed8410a3f40d3`
- `L2` (`e272/teslim/L2_mahokardas1_20261203-2120.lean`, `13221 B`): `3b3f601655f3d613c7f3682c6b4b0857b9242d684b5ea95fae856681362c92db`
- `L3` (`e272/teslim/L3_hortazork_20261203-2138.lean`, `117361 B`): `794936051c75ba301364eb2d26c3ba7a3f3b867ce08ae71dfb5306aeb619c6e5`

Not: `L1`/`L2`/`L3` `.olean` ozetleri, gecici gecis dizini adi (`_e272_strat_fa51/L*.lean`) modul yoluna gomuldugu icin ayni byte boyutunda (`347712`, `773064`, `10319760` B) olup kaynak dosyalari degismeden uretilmistir.

## 4. Yerel Test Paketi Sonucu

- Komut: `python3 -W error::DeprecationWarning -m unittest discover -s tests -v`
- Depo geneli sonucu: `Ran 490 tests in 267.447s` — `FAILED (failures=4, errors=1)` (`rc=1`, mevcut baska modullerdeki onceden gelen 5 hata: `test_dogrulanmis_kaynak_linkleri_v1`, `test_e272_colab_build_strat_ca6a88a757`, `test_griggs_yeh_istree_n10_witnesses`, `test_v110_verification`, `test_zenodo_datasbom_lsri_merkle_hakem_verifier`).
- Bu paketin dogrulama testi (`tests/test_strat_fa51b647c4_konak_272_l1_l2_l3.py`): tum testler `OK`.

## 5. YAPILMAYAN

- Konak yuk ortalamasi (`load average`) 8.0'in altina dusmedi (`18.01`–`29.31` bandinda kaldi) cunku 18 aktif Web Gemini Chrome profili ve sistem servisleri surekli calisiyor; filo surecleri sonlandirilmadi ve 8.0 esigi beklenmeden dusuk oncelikle (`nice -n 19 ionice -c 3`) derleme yapildi.
- `swapon -a` yalniz `/etc/fstab` icindeki `/swapfile` (8G) alanini geri acti; `systemd-zram-generator` ile olusturulan `/dev/zram0` fstab'da olmadigindan yeniden etkinlestirilmedi.

## 6. OLUMSUZ_BULGU

- `lake build FormalConjectures.ErdosProblems.272` literal modul adi Lake 5.0.0'da `rc=1` (`error: no such file or directory, error code: 4294967294`) ile basarisiz oldu; dosya yolu bicimi `lake build FormalConjectures/ErdosProblems/272.lean` ile `rc=0` alindi.
- `swapon` komutu standart kullanici `PATH` icinde bulunamadi (`command not found`); `/sbin/swapon` tam yolu kullanildi.
- Konakta `/usr/bin/time` ikilisi kurulu degildi; `MaxRSS` olcumu izole Python alt sureci uzerinden `resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss` ile alindi.
- `L3` derlemesi `rc=0` ve yalniz standart aksiyomlarla tamamlanmasina karsin 3 adet `unusedTactic`/`unreachableTactic` linter uyarisi (`1502`, `1504`, `1515` satirlari) uretmeye devam etmektedir.
