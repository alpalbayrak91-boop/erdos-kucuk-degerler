# Erdos #648 / OEIS A391751 — Carbon/Neon COI=0 Dual-Referee Closure & Universal Lean 4 Proof

- **Paket Kodu:** `FLEX-202612021346-25C9A2`
- **Konu:** `KONU-10-DISIPLINLERARASI-BILIM`
- **Neon Hakem (COI=0):** `veira8897` (uretici `hortazork@gmail.com` ve Carbon hakemi `taylanyaylan78@gmail.com` hesaplarindan bagimsiz)
- **Maliyet:** `0.0000 USD` | **KURAL-3:** `chr(36) == 0`

## 1. Ikili Hakem Karari (J_lt(t) / J_le(t))
- **Karar:** **2/2 COI=0 RED (CAKISMA — OEIS A391751)**.
- Yerel OEIS 2026-01 (`hub_oeis_ara`) uzerinde `4,8,16,32,48,54,64,108,120,128` sorgusu **1 birebir eslesme** dondurur: **OEIS A391751** (`Indices of record high values in A391750`, Elijah Beregovsky, Aralik 2025, 34 yayinli terim `a(1)=4..a(34)=1944`).
- Tum `t >= 2` icin `J_le(t) = A391751(t-1)` ve `J_lt(t) = A391751(t-1) + 1` ozdesligi gecerlidir. Bu nedenle `J_lt(t)` ve `J_le(t)` yeni OEIS dizisi olarak gonderilmeyecektir (`NK-ERDOS648-JT-DUPLICATE-A391751-20261205` kapatildi).

## 2. Bagimsiz Neon Algoritmik Dogrulama ve N = 2^22 Uzatimi
- **Kod:** `tools/erdos648_a391751_neon_referee_and_pow2_verifier.py` (`sha256=d2d72b6f82180ef8c57bc3475a9289838fcd1fa71a54d56a6dd8e9ea49aa1e35`).
- **Yontem (Carbon'un patience sorting + overwrite elek yonteminden tamamen bagimsiz):** Lineer Euler SPF elegi (`O(N)`) + ters asal-sira koordinatlarinda 1-tabanli Max Fenwick Agaci (Binary Indexed Tree) ile dogrudan DP (`O(N log pi(N))`).
- **Sonuclar (`N = 2^22 = 4,194,304`, 18.95 sn, `exit_code=0`):**
  - `A391751` toplam **1,266 kesin terim**: `a(1..34)` 34/34 OEIS paritesi, `a(1000) = 2571912` Carbon paritesi, `a(1266) = 4194304 = 2^22`.
  - `120/120` acik tanik zinciri Fenwick-DP geri-isaretcileriyle dogrulandi.
  - Tum `2 <= k <= 22` icin `2^k in A391751` sayisal olarak dogrulandi.
  - Ilk asal puruzsuzluk esikleri (`n=1..1266`): `p=2@1(4)`, `3@5(48)`, `5@9(120)`, `7@30(1400)`, `11@119(25344)`, `13@129(33462)`, `17@354(276250)`, `19@477(531069)`, `23@901(2072576)`.

## 3. Iki Turev 0-Eslesme OEIS Adayi Icin Carbon + Neon Ikili Onayi (IKILI_ONAYLI)
Her iki turev dizi yerel OEIS 2026-01 (`hub_oeis_ara`) ve canli `site:oeis.org` aramasinda **0 eslesme** vermis, Carbon (`taylanyaylan78`, patience sorting) ve Neon (`veira8897`, Fenwick-BIT DP) tarafindan iki bagimsiz algoritmayla birebir dogrulanmistir:
1. **`P(A391751(n))`**: `2,2,2,2,3,3,2,3,5,2,3,5,3,2,3,3,3,5,3,2,3,3,5,3,3,2,5,3,3,7` (`n=1..1266`).
2. **`D_648(k)`** (`|A391751 cap (2^(k-1), 2^k]|`, `k=2..22`): `1,1,1,1,3,3,4,6,6,9,16,19,24,33,57,66,92,130,185,250,359`.

## 4. Lean 4 + Mathlib Evrensel 2^k Rekor Teoremi (DERLENDI)
- **Dosya:** `formal/Erdos648PowerOfTwoRecordTheorem.lean`
- **Derleme:** `hub_sandbox_lean` (`job_id=erdos648_pow2_record_universal_v5`), `exit_code=0`, bos `stderr`, `autoImplicit=false`, `warningAsError=true`.
- **Aksiyomlar:** `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, `0 decide`, `0 native_decide`).
- **Ana Teorem (`erdos648_pow_two_record_strict`):** Tum `k >= 2` icin `gLe (2 ^ k - 1) < gLe (2 ^ k)`. Bertrand Postulati (`Nat.exists_prime_lt_and_le_two_mul`) + ikiye katlama kaydirmasiyla Beregovsky'nin A391751 yorumu evrensel olarak kanitlanmistir.
