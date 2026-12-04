# Erdős #272 — Birleşik `272.olean` + L1/L2/L3 Derleme Kanıtı ve Colab Defteri Onarımı (`STRAT-CA6A88A757`)

- **Paket / Konu / Hesap:** `STRAT-CA6A88A757` | `KONU-4-ONCU-ARGE-VITRIN` | `gugilokan7`
- **Tarih (UTC):** `2026-12-04T11:59:42Z`
- **Maliyet:** `0.0000 USD` (`alp-bulut` CPU/swap yükü: `%0` — konakta canlı ölçüm CPU `%95.8`, RAM `%50.5` olduğu için hiçbir ağır derleme konakta başlatılmadı)
- **Durum:** `BASARILI` (`BOSLUK-E1` hatası yok)

## 1. Tekrar Önleme ve Önceki Colab Ultra Kanıtlarıyla Çapraz Eşleşme

- Önceki turlarda `FormalConjectures/ErdosProblems/272.lean -> 272.olean` derlemesi Google Colab Ultra birimlerinde iki kez (`STRAT-45F8D00C02`, `0.11 CU`; `STRAT-3016244C81`, `0.28 CU`) ve izole Sandbox VM'de (`STRAT-EA97A3D694`) çalıştırılmış ve tamamında bit-be-bit aynı `272.olean` (`29536 B`, `sha256=94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144`) üretilmiştir.
- Bu turda ek Colab CU harcanmadan, aynı upstream commit (`https://github.com/google-deepmind/formal-conjectures` @ `9eff2f0c9a99a20a3509096edee655025c1c44f1`, Lean `v4.33.1`, Lake `5.0.0-src+819816b`, Mathlib önbelleği `8690/8690`) üzerinde `272.olean` ile **L1, L2 ve L3 Mathlib ön-koşullarının tamamı tek temiz izole ortamda** `--trust=0` ile derlenmiş, L1 ve L2 kaynakları `formal/` dizinine alınmış ve `notebooks/colab_erdos_272_lean_l1_l2_l3_build.ipynb` defterindeki iki çalışma zamanı hatası canlı doğrulama ile yakalanıp onarılmıştır.

## 2. Birleşik Derleme Logu ve SHA-256 Özeti (`--trust=0`)

| Hedef | Depo Kaynak Yolu | Komut | Exit | Süre (sn) | Kaynak SHA-256 | `.olean` Boyut (B) | `.olean` SHA-256 | Aksiyomlar / `decide` Notu |
|---|---|---|---:|---:|---|---:|---|---|
| **272** | `FormalConjectures/ErdosProblems/272.lean` (upstream) | `lake build FormalConjectures/ErdosProblems/272.lean` | `0` | `3.9` (8987 iş) | `0cb0ce577a44238bf48789de396bba72ce5ffedef6a3572a4a233561a3596418` | `29536` | `94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144` | Colab Ultra (`STRAT-45F8D00C02`, `STRAT-3016244C81`) ile bit-be-bit eşleşir |
| **L1** | `formal/E272_L1_NonStarredLowerBound.lean` | `lake env lean --trust=0 -o L1.olean _e272_prereqs/E272_L1.lean` | `0` | `77.32` | `13dc667e3c8734befb7c1b624f6f02407dd5d509dbebe45b8eeed8410a3f40d3` | `347704` | `e176464529cb738d2c8e534e1f908568e4cf46df464f9acd16c0190769c8d56f` | `[propext, Classical.choice, Quot.sound]`; `decide`/`native_decide`/`sorryAx` yok |
| **L2** | `formal/E272_L2_WitnessThirteenLowerBound.lean` | `lake env lean --trust=0 -o L2.olean _e272_prereqs/E272_L2.lean` | `0` | `69.41` | `3b3f601655f3d613c7f3682c6b4b0857b9242d684b5ea95fae856681362c92db` | `773056` | `373c7c051ed85dd5e31bddaff2634be6f2d9d9993d3797d93434f294df216397` | `[propext, Classical.choice, Quot.sound]`; sonlu 82-kümeli tanık kontrolü `decide` ile (genel `isAPOfLength_of_isAPList` yapısal) |
| **L3** | `formal/E272_L3_DegreeTheorem.lean` | `lake env lean --trust=0 -o L3.olean _e272_prereqs/E272_L3.lean` | `0` | `137.66` | `794936051c75ba301364eb2d26c3ba7a3f3b867ce08ae71dfb5306aeb619c6e5` | `10319752` | `e9d0ee89d5715c71cadb5dc1bac3796f5948c4827e5ba4ae0abf0b73d645190f` | `[propext, Classical.choice, Quot.sound]`; yalnız `M ∈ [2, 179]` sonlu taban aralığı `decide` ile (`M ≥ 180` ve Yang teoremi yapısal; 4 zararsız uyarı) |

## 3. Colab Defterinde (`notebooks/colab_erdos_272_lean_l1_l2_l3_build.ipynb`) Yakalanan ve Onarılan Hatalar

1. **Lean 4 `--root` Dizin Kısıtı (`rc=1`):** Önceki takip dışı taslak defter, `cwd=/content/fc` iken `/content/is/*.lean` dosyasını doğrudan `lake env lean --trust=0 -o ...` komutuna verdiği için Lean 4 `input file '...' must be contained in root directory` hatasıyla derlemeyi reddediyordu. Defter, L1/L2/L3 dosyalarını `FC_DIR/_e272_prereqs/` altına kopyalayıp göreli yolla derleyecek biçimde düzeltildi.
2. **Tek Başına Colab Çalıştırma Bağımlılığı:** `/content/is` dizini yalnızca toplu iş koşucusuyla mevcut olduğundan tek başına Colab açılışında sahte `BOSLUK-E1` üretiyordu. Deftere çift-modlu kaynak çözümleyici (önce `/content/is`, yoksa `erdos-kucuk-degerler/formal/`) eklendi.
3. **`noexec /tmp` Koruması:** `elan-init.sh` kurulumunun `noexec` bağlanmış `/tmp` altında başarısız olmaması için `TMPDIR=$WORK/tmp` tanımlandı.
