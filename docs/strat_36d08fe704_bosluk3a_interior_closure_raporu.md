# STRAT-36D08FE704 — Erdős #272 Genel İki-Yıldız Rejimi BOŞLUK 1-3 Durumu, İç-`x` Evrensel Kapanışı ve `N = 13..15` Kesin CP-SAT Sertifikası

- **Paket:** `STRAT-36D08FE704` | **Eylem:** `EYLEM-62571` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `mahokardas1`
- **Maliyet:** `0.0000 USD` (Modal token ortamda bulunmadığından uzak konteyner açılmadı; tüm ağır CP-SAT taramaları izole sandbox VM'de 0.00 USD ile çalıştırıldı).
- **Yeni Lean 4 Dosyası:** `FormalConjectures/ErdosProblems/Erdos272TwoStarBosluk3aInteriorClosure.lean` (`hub_sandbox_lean` `job_id=strat_36d08fe704_bosluk3a_interior_v4`, `exit_code=0`, 0 hata, 0 uyarı, 7/7 evrensel teorem, `sorry` yok, `decide` yok, `native_decide` yok).
- **Yeni Test Dosyası:** `tests/test_erdos272_bosluk3a_interior_and_n15.py`.
- **Yeni Tanık/Sertifika Dosyası:** `data/erdos272_bosluk3a_interior_and_n13_15_cert.json`.

## 1. BOŞLUK 1, 2 ve 3 Güncel Durum ve Eksik Adım Tablosu

| BOŞLUK | Mevcut Gerekçe / Kapsam | Durum | Bu Turda (`STRAT-36D08FE704`) Eklenen Yeni Katkı |
|---|---|---|---|
| **BOŞLUK 1** | `|C*_{a,b}| <= 8(N-1)` ve 5-yıldız toplamı `<= 48N-52` (`STRAT-FBB6C30E83`, `STRAT-553498AA25`, `STRAT-350ABD237D`) | **KANITLANDI** | Tekrar edilmedi; mevcut evrensel kapanış korundu. |
| **BOŞLUK 2** | Tek kaçınıcı ara bandı `2 <= m < eps_x` dahil tüm `m >= 1` için `|F| <= C(N,2) < C(N,2)+1` (`STRAT-69AE77F028`, `STRAT-350ABD237D`) | **KANITLANDI** | Tekrar edilmedi; mevcut evrensel kapanış korundu. |
| **BOŞLUK 3A (Uç `x`)** | `Q_0 in F_y`, `x in {1, N}`, `2*m_y + 4 <= N`, AP-ağırlıklı `Z_x U Z_xy` (`STRAT-350ABD237D`) | **KANITLANDI** | Tekrar edilmedi. |
| **BOŞLUK 3A (İç `x`)** | `Q_0 in F_y`, iç `2 <= x <= N - 1`, `2*m_y + 4 <= N`, AP-ağırlıklı `Z_x U Z_xy` (önceki turda AÇIK bırakılmıştı) | **KANITLANDI (YENİ)** | 7 evrensel Pure-Init Lean 4 teoremi (`decide` yok): Ata-binmeme lemması (`bosluk3a_no_straddle_ap_when_q0_in_fy`), tek-yönlü zorlama, kaydırılmış bütçe, iç-`x` çekirdek-korumalı AP enjeksiyonu ve `|F| <= C(N,2) + 1` tam kapanışı. |
| **BOŞLUK 3A (Eğri `Z_x^*`)** | `A \ {x}` en az 3 öğeli AP olan eğri üyeler için çekirdek-korumalı `x`-kötü çift varlığı | **KANITLANDI (ALT-LEMMA)** | `bosluk3a_interior_x_curved_has_core_bad_pair` (evrensel, `decide` yok) + `N=6..14` CP-SAT'ta `max(|Z_x^*| - |K_x \ Q_{F_y}|) = 0`. |
| **BOŞLUK 3 (Genel `N`)** | Büyük `m_y` (`2*m_y + 4 > N`), çoklu eğri çakışma ve `Q_0 notin F_y` Alt-Rejim 3B | **ACIK** | `Bosluk3RemainingOpenTarget` (`|F_y| + |Z_x^*| <= 1 + m_y + |K_x U Q_{F_y}|`) Alt-Rejim 3A için `N = 13, 14, 15` boyunca **274/274 OPTIMAL, 0 karşı-örnek** olarak sertifikalandı. |

## 2. `N = 13..15` Kesin OR-Tools CP-SAT Sertifikası (`Bosluk3RemainingOpenTarget`, Alt-Rejim 3A)

- `N = 13`: 78/78 OPTIMAL, `max_violation = 0`, 8.766 s.
- `N = 14`: 91/91 OPTIMAL, `max_violation = 0`, 15.107 s.
- `N = 15`: 105/105 OPTIMAL, `max_violation = 0`, 25.206 s.
- Toplam: **274/274 OPTIMAL**, `max_violation = 0` (tüm `x in [1..floor(N/2)]`, tüm `y != x`, tüm `m_y`, hem AP hem eğri `Z_x^*` dahil).
