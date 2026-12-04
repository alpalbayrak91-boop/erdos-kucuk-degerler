# Erdos #272 ve L1/L2/L3 Tek-Cekirdekli Derleme, Bellek Tavani ve SHA-256 Kaydi (STRAT-3506CD4FB1)

- **Paket / Hesap**: `STRAT-3506CD4FB1` / `alchengtang7` (`KONU-4-ONCU-ARGE-VITRIN`)
- **Bagimsiz Capraz Dogrulama**: `BLG-BE3FB6B0` (`IS-BLG-BE3FB6B0`, onceki kosu `STRAT-64D6607FD5`)
- **Zaman (UTC)**: `2026-12-04T04:04:08Z` -> `2026-12-04T04:24:38Z`
- **Maliyet**: `0.00 USD`
- **Toolchain**: Lean `4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), `formal-conjectures` commit `c22ce12c128053a0548b1a80a200344bdedb17a0`

## 1. Konak Swap ve PID 1636776 Denetimi

- **PID 1636776**: `NOT_RUNNING` (aktif degil; sonlandirma gerekmedi).
- **Hardlink surecleri**: `NONE`.
- **Yuk ortalamasi**: once `6.71, 9.54, 15.87` -> sonra `6.19, 8.55, 10.79`.
- **Swap tuketimi**: once `11.07 / 16.00 GiB` (`/dev/zram0`: `8388492 KiB`, `/swapfile`: `3219752 KiB`) -> sonra `10.89 / 16.00 GiB` (`/dev/zram0`: `8358660 KiB`, `/swapfile`: `3058800 KiB`).
- **Musait RAM**: once `30.37 GiB` -> sonra `37.39 GiB`.

## 2. Tek-Cekirdekli, `nice -n 19`, `-j 1` Derleme ve Bellek Tavani Olcumu

Tum hedefler `systemd-run --user --slice=alplab-agir.slice -p MemoryMax=6G -p CPUQuota=100% -p IOSchedulingClass=idle` altinda `nice -n 19 taskset -c 0 lake env lean --trust=0 -j 1` ile derlendi ve her hedef icin `os.wait4` `ru_maxrss` olculdu:

| Hedef | Exit | Sure (sn) | Max RSS (MiB) | Aksiyomlar | `decide` Kullanimi |
|---|---:|---:|---:|---|---|
| `272` | 0 | 380.24 | 3737.65 | Upstream bildirim (5 `sorry`) | Yok (bildirim dosyasi) |
| `L1` | 0 | 359.29 | 6720.47 | `[propext, Classical.choice, Quot.sound]` | Yok |
| `L2` | 0 | 20.23 | 6907.89 | `[propext, Classical.choice, Quot.sound]` | Sonlu 82-kumeli tanik listesi kontrolu |
| `L3_mahokardas1` | 0 | 192.91 | 7582.45 | `[propext, Classical.choice, Quot.sound]` | Sonlu taban `M in [2, 120]` |
| `L3_hortazork` | 0 | 273.94 | 7370.28 | `[propext, Classical.choice, Quot.sound]` | Sonlu taban `M in [2, 179]` |

- **Olculen tavan `ru_maxrss`**: `7582.45 MiB` (`7764424 KiB`, `L3_mahokardas1`; Linux `ru_maxrss` bellege eslenen Mathlib `.olean` sayfalarini da sayar, cgroup `MemoryMax=6.0 GiB` altinda OOM yasanmadi).

## 3. SHA-256 Dogrulama Kaydi (`.olean` ve `.lean`)

| Artefakt | Boyut (bayt) | SHA-256 | `STRAT-64D6607FD5` Eslesme |
|---|---:|---|---|
| `272.olean` (lake build) | 29536 | `94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144` | Birebir ayni |
| `272.olean` (fresh `-o`) | 29432 | `805bd099547d5fe4e92e9a1d0e9caed31defe3c066e712ff2bf720d80149f950` | `STRAT-EA97A3D694` yerel ile birebir ayni |
| `L1.olean` | 347392 | `621fda6e9997ace88b7942275e072c3806e0dbb809b9de2d682bdc0b29d05489` | Birebir ayni |
| `L2.olean` | 772360 | `82cbe6155c8912c1873003d9f0712b3ed8426fb6c52c0228abc0fe7e77837d8e` | Birebir ayni |
| `L3_mahokardas1.olean` | 9872712 | `fa6ab2345b93a33cdf703a7766706224948d397f993410e60ddd97ef3789ae51` | Birebir ayni |
| `L3_hortazork.olean` | 10318440 | `2ea47fc1cb743664792fbf23f42d75fbf392316bb250f39dd6ab80d78790023a` | Birebir ayni |
