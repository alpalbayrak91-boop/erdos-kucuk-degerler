# Upstream PR Preparation Kit: `google-deepmind/formal-conjectures` (`SparseRuler.lean`)

- **Is ID:** `IS-AHORTAZ-55E6FD` | **Paket:** `SAAT-hortazork-202612011820` | **Hesap:** `hortazork@gmail.com` | **Maliyet:** `0.0000 USD`
- **Dayanak:** `V15-TUR-20261129081629-59EDC6` (`IS-K3-WICHMANN-COMPLETENESS-8F16BA`) ve `FLEX-202611290816-C2AC20`
- **Hedef Upstream Dosya:** [`FormalConjectures/Wikipedia/SparseRuler.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/SparseRuler.lean) (blob SHA `e5f9d35a5b75ac2d3012569d9c6b6cc918a9fdc8`, `lean-toolchain`: `leanprover/lean4:v4.33.1`)
- **Kalici Harici Kanit Permalinki:** [`formal/SparseRulerUpstreamPrProof.lean` @ `3cccd67215c841fe45cdfa4ce105291eb22a3789`](https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/3cccd67215c841fe45cdfa4ce105291eb22a3789/formal/SparseRulerUpstreamPrProof.lean) (blob SHA `a6e9eea7c7e9617ca06d937c05a3bac75e57e23c`)

## 1. Upstream Politika Denetimi ve Kalici Permalink Cozumu

Canli GitHub API uzerinden [`CONTRIBUTING.md`](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md), [`PROOFS.md`](https://github.com/google-deepmind/formal-conjectures/blob/main/PROOFS.md) ve [`AGENTS.md`](https://github.com/google-deepmind/formal-conjectures/blob/main/AGENTS.md) kurallari denetlenmistir:

1. **25-50 Satir Ispat Siniri (`CONTRIBUTING.md` ve `PROOFS.md`):**
   - `FormalConjectures/` bir bildirim (statement) deposudur; 25-50 satirdan uzun ispatlar dogrudan `FormalConjectures/` dosyasina kabul edilmez.
   - Uzun ispatlar icin harici bir Lean 4 deposunda barindirma ve `@[formal_proof using lean4 at "<stable-permalink>"]` ile baglama zorunludur.
   - Bu turda `formal/SparseRulerUpstreamPrProof.lean` (1,234 satir, 9 genel teorem) `alpalbayrak91-boop/erdos-kucuk-degerler` deposuna commit `3cccd67215c841fe45cdfa4ce105291eb22a3789` ile yayinlanmis ve `<COMMIT_SHA>` yer tutucusu kalici permalink ile degistirilmistir.
2. **Kisa `API` Ispatlari (15 Satir Alti, `omega` ile Genel Kanit):**
   - `wichmannGaps_avoids_A349978` (12 satir): OEIS [A349978](https://oeis.org/A349978) icindeki 5 bilinen Wichmann-disi optimal cetvel uzunlugunun (`1, 13, 17, 23, 58`) hicbir `(r, s)` cifti icin `(wichmannGaps r s).sum` tarafindan uretilmedigini kanitlar.
   - `wichmannGaps_length_step` (3 satir): `(r, s + 4)` ile `(r + 1, s)` yapilandirmalarinin esit segment sayisina (`4r + s + 6`) sahip oldugunu kanitlar.
   - `wichmannGaps_sum_lt_step_iff` (11 satir): Esit segment sayili iki Wichmann cetveli arasinda `(wichmannGaps r (s + 4)).sum < (wichmannGaps (r + 1) s).sum ↔ 2 * r < s` gecis esigini (`s = 2 * r` noktasinda esitlik, ornegin `W(0, 4).sum = W(1, 0).sum = 15`) kanitlar.
3. **Lean 4.36.0 + Mathlib Kernel Dogrulamasi (`hub_sandbox_lean`):**
   - `job_id=is_ahortaz_55e6fd_full_sparse_ruler_upstream_v8`: `exit_code=0`, 9/9 genel teorem (`wichmannGaps_length`, `wichmannGaps_sum`, `wichmannGaps_isComplete`, `isComplete_reverse`, `wichmannGaps_reverse_isComplete`, `wichmannGaps_avoids_A349978`, `wichmannGaps_reverse_avoids_A349978`, `wichmannGaps_length_step`, `wichmannGaps_sum_lt_step_iff`), `set_option autoImplicit false`, `set_option warningAsError true`, yalniz standart `[propext, Classical.choice, Quot.sound]` aksiyomlari.

## 2. Kalici Permalinkli Upstream PR Yamasi (`FormalConjectures/Wikipedia/SparseRuler.lean`)

```diff
--- a/FormalConjectures/Wikipedia/SparseRuler.lean
+++ b/FormalConjectures/Wikipedia/SparseRuler.lean
@@ -88,6 +88,51 @@ lemma wichmannGaps_sum (r s : ℕ) :
   simp only [wichmannGaps, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
     smul_eq_mul]
   ring
 
+/-- Every Wichmann ruler `W(r, s)` is complete [Wi63]. -/
+@[category API, AMS 5, formal_proof using lean4 at
+  "https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/3cccd67215c841fe45cdfa4ce105291eb22a3789/formal/SparseRulerUpstreamPrProof.lean"]
+theorem wichmannGaps_isComplete (r s : ℕ) : IsComplete (wichmannGaps r s) := by
+  sorry
+
+/-- None of the five known non-Wichmann optimal ruler lengths `1, 13, 17, 23, 58`
+(OEIS [A349978](https://oeis.org/A349978)) is attained by `W(r, s)`. -/
+@[category API, AMS 5]
+lemma wichmannGaps_avoids_A349978 (r s : ℕ) :
+    (wichmannGaps r s).sum ≠ 1 ∧
+      (wichmannGaps r s).sum ≠ 13 ∧
+      (wichmannGaps r s).sum ≠ 17 ∧
+      (wichmannGaps r s).sum ≠ 23 ∧
+      (wichmannGaps r s).sum ≠ 58 := by
+  rw [wichmannGaps_sum]
+  match r with
+  | 0 => omega
+  | 1 => omega
+  | 2 => omega
+  | k + 3 =>
+    have hge : 4 * 3 * 5 ≤ 4 * (k + 3) * ((k + 3) + s + 2) :=
+      Nat.mul_le_mul (by omega) (by omega)
+    omega
+
+/-- Shifting `(r, s + 4)` to `(r + 1, s)` preserves the segment count of `wichmannGaps`. -/
+@[category API, AMS 5]
+lemma wichmannGaps_length_step (r s : ℕ) :
+    (wichmannGaps (r + 1) s).length = (wichmannGaps r (s + 4)).length := by
+  rw [wichmannGaps_length, wichmannGaps_length]
+  omega
+
+/-- Among the two equal-segment configurations `(r, s + 4)` and `(r + 1, s)`,
+`W(r + 1, s)` is strictly longer if and only if `2 * r < s`. -/
+@[category API, AMS 5]
+lemma wichmannGaps_sum_lt_step_iff (r s : ℕ) :
+    (wichmannGaps r (s + 4)).sum < (wichmannGaps (r + 1) s).sum ↔ 2 * r < s := by
+  rw [wichmannGaps_sum, wichmannGaps_sum]
+  have ha : r + (s + 4) + 2 = (r + s) + 6 := by omega
+  have hb : 4 * (r + 1) = 4 * r + 4 := by omega
+  have hc : r + 1 + s + 2 = (r + s) + 3 := by omega
+  rw [ha, hb, hc]
+  clear ha hb hc
+  simp only [Nat.add_mul, Nat.mul_add]
+  omega
+
 /-- **Wichmann's conjecture on optimal rulers.** Every optimal ruler of sufficiently large
 length is a Wichmann ruler `W(r, s)` (up to reflection, i.e. reversing the segment list).
 Posed by Wichmann [Wi63]. The Wikipedia article records that no optimal ruler of length
```

## 3. Hazir PR Basligi ve Govde Metni (`AGENTS.md` Uyumlu)

**PR Title:**
`feat(Wikipedia/SparseRuler): add wichmannGaps_isComplete and Wichmann parameter API lemmas`

**PR Body:**
```markdown
Adds four API declarations for `SparseRuler.wichmannGaps` in `FormalConjectures/Wikipedia/SparseRuler.lean`:

- `SparseRuler.wichmannGaps_isComplete`: states that every Wichmann ruler `W(r, s)` is complete (`IsComplete (wichmannGaps r s)`), linking to an external Lean 4 proof via `@[formal_proof using lean4 at "https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/3cccd67215c841fe45cdfa4ce105291eb22a3789/formal/SparseRulerUpstreamPrProof.lean"]` (per `PROOFS.md`, keeping the statement file concise rather than inlining the constructive zone-decomposition proof).
- `SparseRuler.wichmannGaps_avoids_A349978`: proves inline that `(wichmannGaps r s).sum` never attains any of the five OEIS A349978 non-Wichmann optimal lengths (`1, 13, 17, 23, 58`) cited in the module docstring.
- `SparseRuler.wichmannGaps_length_step` and `SparseRuler.wichmannGaps_sum_lt_step_iff`: prove inline that `(r, s + 4)` and `(r + 1, s)` have equal segment count `4r + s + 6` and that `W(r + 1, s)` is strictly longer than `W(r, s + 4)` if and only if `2 * r < s`.

**Checks**
- Standalone proof file verified against the exact `Finset.IsDifferenceBasis`, `SparseRuler.marks`, `SparseRuler.IsComplete`, and `SparseRuler.wichmannGaps` definitions with `set_option warningAsError true` and `set_option autoImplicit false`.
- `#print axioms` on all 9 declarations in `formal/SparseRulerUpstreamPrProof.lean`: `[propext, Classical.choice, Quot.sound]` only (no `sorryAx`, no `native_decide`).

**Use of AI:** The Lean proof and PR draft were prepared with AI assistance and mechanically verified by Lean 4.
```
