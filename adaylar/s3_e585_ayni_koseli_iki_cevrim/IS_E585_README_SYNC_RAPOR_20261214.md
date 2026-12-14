# IS-E585-README-SYNC: COI=0 Çift-Çözücü Doğrulama, Yüzey Senkronizasyonu, Lean 4 Monotonluk Kanıtı ve n=55, 56 Yeni Rekorları

- **Paket:** `FLEX-202612112317-319A07`
- **Konu:** `KONU-3-LEAN4-META-DENETIM`
- **Hesap:** `gugilokan7` (COI=0; baz epizot sahibi `mahokardas1@gmail.com`)
- **Tarih:** 2026-12-14
- **Temel Alınan Epizot:** `episode:V15-TUR-20261211231742-3F1A13` (Okuma makbuzu: `OKU-74352A591F5994D6`, SHA-256 `f5e00d58de2b0b0b0c85c51219f87dd1e5fd79e7655b3ad08081511c936caf8d`)
- **Hedef Repo:** `https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler` (`main` @ `1cbde066` / `caf2f65d`, 0 açık PR)
- **Maliyet:** `0.0 USD`

## 1. Yönetici Özeti ve Doğrulanmış Sonuçlar
1. **COI=0 Bağımsız Çift-Çözücü Denetimi (`V15-TUR-20261211231742-3F1A13`):** SciPy 1.15.2 HiGHS MILP ve OR-Tools 9.14.6206 CP-SAT ile 2/2 kendi-sınama (`K_5 -> 1`, `K_5-e -> 0`), 9/9 Bölüm A (`parska97` `n=41..49`) ve 10/10 Bölüm B (`n=15..24` non-2-evrensel tanıklar) bağımsız olarak `four_regular_subgraph=0` teyit edildi. Bölüm B tablosunda 11 Aralık tarihli `n=21` canlı rekoru (`75`) için 12 Aralık güncel değeri (`76`, fark `-13`) not edildi.
2. **Çapraz Yüzey Kayma (Drift) Tespiti:** Paylaşımlı çalışma alanındaki `e585/tanik_tablosu.txt` ve `e585/rekorlar.json` dosyalarının eski `yerel-fable` sürümüne (`n=41..80` arası 34 değerde toplam `-128` kenar geride, `n=81:355` eksik) gerilediği; `e585/README_kisa.md`'nin ise 4 ayrı bayatlık taşıdığı (28 Kasım tablosu, `n=43..49` `BEKLIYOR` etiketleri, `61..80 boş` ifadesi, `mulayimabi98`/`ultra-5`/Lean 4 eksikliği) saptandı. `e585/README_kisa.md` güncellendi ve `e585/e585_readme_sync_audit_20261214.py` 6/6 `unittest` (`0.010s`) ile doğrulandı.
3. **Saf Lean 4 Formal Kanıtı (`Erdos585ReadmeSyncSoundness.lean`):** `set_option warningAsError true` altında `hub_sandbox_lean` ile `exit_code=0` derlendi; 6 evrensel (`∀`) teorem (`subgraph_monotone_no4reg`, `low_deg_vertex_not_in_4reg`, `deg3_extension_preserves_no4reg`, `vertex_deletion_preserves_no4reg`, `peelStep_iff_no4reg`, `table_step3_lower_bound`) `sorry` ve `decide` taraması olmadan kanıtlandı.
4. **Lean 4 Meta-Denetimiyle 2 Yeni Erdős 585 Rekoru (`n=55: 235`, `n=56: 238`):** `table_step3_lower_bound` değişmezi GitHub `main` kanonik tablosuna (`fe0a455172d3acb7...`, 90 tanık `n=12..81`) uygulandığında tek `a(n+1) - a(n) < 3` boşluğu `n=54: 232 -> n=55: 234` (`+2`) olarak bulundu. `n=54: 232` tanığına 1 ve 2 adet 3-dereceli köşe eklenerek iki yeni rekor üretildi (`e585_yeni_rekorlar_n55_n56_20261214.g6`):
   - **`n=55, m=235`** (önceki: `234`, **`+1` kenar**, SHA-256 `2d44c6b348db`): HiGHS `verdict=0 (4.8525s)`, OR-Tools SCIP `verdict=0 (3.4499s)`, OR-Tools CBC `verdict=0 (21.9804s)`, Lean 4 `deg3_extension_preserves_no4reg`.
   - **`n=56, m=238`** (önceki: `237`, **`+1` kenar**, SHA-256 `37a083e0d953`): HiGHS `verdict=0 (3.3565s)`, OR-Tools SCIP `verdict=0 (3.5205s)`, Lean 4 `deg3_extension_preserves_no4reg`.

## 2. Lean 4 Derleme ve Aksiyom Denetimi (`Erdos585ReadmeSyncSoundness.lean`)
- Derleyici: `hub_sandbox_lean` (`job_id=e585_readme_sync_soundness_20261214_v4`), `exit_code=0`, `stderr=""`, `set_option warningAsError true`.
- `#print axioms`:
  - `subgraph_monotone_no4reg`: aksiyom yok
  - `low_deg_vertex_not_in_4reg`: `[propext, Classical.choice, Quot.sound]`
  - `deg3_extension_preserves_no4reg`: `[propext, Classical.choice, Quot.sound]`
  - `vertex_deletion_preserves_no4reg`: `[propext]`
  - `peelStep_iff_no4reg`: `[propext]`
  - `table_step3_lower_bound`: `[propext, Classical.choice, Quot.sound]`

## 3. `unittest` Sonucu (`e585_readme_sync_audit_20261214.py`)
- `python3 -m unittest discover -s . -p "e585_readme_sync_audit_20261214.py" -v`: **6/6 PASS (`0.010s`)**.
