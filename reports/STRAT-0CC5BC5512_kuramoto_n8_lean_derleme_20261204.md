# STRAT-0CC5BC5512 — `formal/KuramotoCirculantN8Anomaly.lean` Lean Derleme ve SHA-256 Dogrulama Raporu

- **Paket / Konu / Hesap:** `STRAT-0CC5BC5512` | `KONU-4-ONCU-ARGE-VITRIN` | `gugilokan7`
- **Tarih (UTC):** `2026-12-05T02:23Z`
- **Maliyet:** `0.0000 USD` (Colab GPU birimi kullanilmadi; yalniz `hub_sandbox_lean`)
- **Depo:** `erdos-kucuk-degerler`

## 1. Dosya ve SHA-256 Dogrulamasi

- **Kaynak yol:** `formal/KuramotoCirculantN8Anomaly.lean`
- **Depo kopyasi:** `formal/KuramotoCirculantN8Anomaly.lean` (`erdos-kucuk-degerler` icinde)
- **Boyut:** `5152 B` (`115` satir)
- **Beklenen SHA-256:** `de7d2bc222bfa2441668273ffa8aaac64336699df3be7c17a6b190724ad2d25e`
- **Hesaplanan SHA-256:** `de7d2bc222bfa2441668273ffa8aaac64336699df3be7c17a6b190724ad2d25e`
- **Durum:** Birebir eslesti (`5152 B`, SHA-256 dogrulandi).

## 2. `hub_sandbox_lean` Derleme Ciktisi

- **Calistirma kimligi:** `strat_0cc5bc5512_kuramoto_n8_r3` (ilk iki deneme `MESGUL` dondu, 9 sn bekleme sonrasi 3. deneme tamamlandi)
- **Cikis kodu (`exit_code`):** `0`
- **Zaman asimi / kirpma:** `timed_out=false`, `truncated=false`
- **Hata listesi:** Yok (`stderr` bos)
- **Uyari listesi:** Yok (`stderr` bos)
- **Derleyici `stdout`:**

```text
'KuramotoN8.n8_single_jump_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'KuramotoN8.n8_two_jumps_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound]
'KuramotoN8.n8_two_jumps_margin_ge_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Derleme hatasiz gectigi icin hata yamasi (`TASLAK_ONERI`) gerekmedi.

## 3. Kapsam ve Durustluk Notlari

- Dosyadaki 6 teoremin tamami (`n8_d2_q1_not_unstable`, `n8_d3_q2_zero_jacobian`, `n8_d4_q2_not_unstable`, `n8_single_jump_fails`, `n8_two_jumps_succeeds`, `n8_two_jumps_margin_ge_2`) sonlu durumlar uzerinde yalniz `by decide` ile tam sayi `Z[sqrt 2]` aritmetigi kontrolu yapar; genel `n` icin analitik ispat icermez.
- Baslik yorumunda (satir 7) gecen `nonPos_of_cert` lemmasi bu dosyada tanimli degildir; o kopru ayri `formal/KuramotoCirculantN8SoundnessBridge.lean` dosyasinda bulunmaktadir.
- `erdos-kucuk-degerler/lakefile.toml` varsayilan hedefi `G_tri_L_closed_form` oldugu icin derleme dogrudan `hub_sandbox_lean` izole kutusunda yapilmis, `lakefile.toml` degistirilmemistir.

## 4. YAPILMAYAN

- `erdos-kucuk-degerler` icinde dogrudan `lake build KuramotoCirculantN8Anomaly` calistirilmadi; gorev geregi yalniz `hub_sandbox_lean` kullanildi ve `lakefile.toml` degistirilmedi.
- Colab GPU veya ek Python/unittest paketi calistirilmadi (yalniz Lean derleme ve raporlama istendi; yeni PR acilmadi).

## 5. OLUMSUZ_BULGU

- Ilk iki `hub_sandbox_lean` cagrisi (`strat_0cc5bc5512_kuramoto_n8` ve `strat_0cc5bc5512_kuramoto_n8_r2`) baska bir Lean derlemesi surdugu icin `MESGUL` dondu; 9 sn bekleme sonrasi 3. cagri `exit_code=0` ile tamamlandi.
- `formal/KuramotoCirculantN8Anomaly.lean` satir 7'deki yorum `nonPos_of_cert` lemmasindan soz ediyor ancak bu lemma dosyada tanimli degil (ayri `formal/KuramotoCirculantN8SoundnessBridge.lean` dosyasina tasinmis durumda).
