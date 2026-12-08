# Erdos Problem 210: Centered Boroczky `n == 1 (mod 4)` Variant and Post-PR #1 Upstream PR Audit (2026-12-08)

## 1. Executive Summary
- **Problem**: Erdos Problem 210 (`f(n)` = minimum number of ordinary lines determined by `n` non-collinear points in the real Euclidean plane `EuclideanSpace R (Fin 2)`).
- **Prior Baseline**:
  - `Erdos210.erdos_210.variants.even_upper_bound` (`forall^f n in atTop, Even n -> 2 * f n <= n`) closed under `KABUL_GERCEK_TRUST0` (`formal/Erdos210EvenUpperBound.lean`, SHA-256 `67e2acca65a9e92f1cbc00fbd814638322f57793b832ee18a5552963c0d609b7`).
  - Palomar Registry formalization `erdos210-palomar` (`PALOMAR-2026-12-05-000062`, CI Run #5 `47603142486` PASS).
  - Open PRs on `google-deepmind/formal-conjectures` touching `FormalConjectures/ErdosProblems/210.lean`: `#9284` (`variants.seven`), `#9309` (`parts.i`, `lower_bound`, `parts.ii`), `#9469` (`variants.csima_sawyer`), and `#9658` (`variants.even_upper_bound`). Zero open PRs existed for the `n == 1 (mod 4)` centered Boroczky upper bound matching `erdos_210.variants.green_tao_odd`.
- **New Closure (`n == 1 (mod 4)`, `n = 4 * k + 1`)**:
  - Centered Boroczky `(4 * k + 1)`-point construction `boroczkyCenterSet k`: regular `2 * k`-gon vertices `P(2k, 0..2k-1)` + center `O_pt(2k)` + `2 * k` points at infinity `Q(2k, 0..2k-1)` mapped into `EuclideanSpace R (Fin 2)` via the projective chart `cos(pi/(4k))*x + sin(pi/(4k))*y + 2*z != 0`.
  - Exact ordinary-line classification for all `k >= 2` (`n >= 9`): `ordinaryLines (boroczkyCenterSet k)` equals the disjoint union of `2 * k` polygon tangent lines `line[R, P(2k, i), Q(2k, (2i) mod 2k)]` and `k` opposite-parity center rays `line[R, O_pt(2k), Q(2k, l)]` (`l % 2 != k % 2`), giving `(ordinaryLines (boroczkyCenterSet k)).card = 3 * k` and `f(4 * k + 1) <= 3 * k`.
  - Sharp small case `k = 1` (`n = 5`): `(ordinaryLines (boroczkyCenterSet 1)).card = 4`, proving `f 5 <= 4` (matching OEIS A003034 `f(5) = 4`).
  - Upstream-compatible corollaries matching `FormalConjectures/ErdosProblems/210.lean`:
    - `Erdos210.erdos_210.variants.mod_four_one_upper_bound : forall^f n : N in atTop, n % 4 = 1 -> f n <= 3 * (n / 4)`
    - `Erdos210.erdos_210.variants.mod4_eq1_upper_bound : forall^f n : N in atTop, n % 4 = 1 -> 4 * f n <= 3 * (n - 1)`
    - `Erdos210.eventually_mod_four_one_exact` (odd counterpart of `eventually_even_exact`, combining `green_tao_odd` and `mod_four_one_upper_bound` to yield `f n = 3 * (n / 4)` for sufficiently large `n % 4 = 1`).

## 2. Exact Cyclotomic & Rational Python Verification (`k = 1..12`, `n = 5..49`)
- **Verifier**: `tools/erdos210_boroczky_mod4_eq1_exact.py` (exact arithmetic in `Z[zeta_{8k}] = Z[X] / (Phi_{8k}(X))` and `Q^2`, zero floating-point operations).
- **Test Suite**: `tests/test_erdos210_boroczky_mod4_eq1_exact.py` (`5/5` tests `OK`, `hub_sandbox_python` `job_id = erdos210_boroczky_mod4_eq1_py_20261208`, `exit_code = 0`).
- **Spectrum Certificate**: `hub_sandbox_lean` `job_id = erdos210_mod4_eq1_spectrum_cert_20261208` (`exit_code = 0`, axioms `[propext, Classical.choice, Quot.sound]`).

| `k` | `n = 4k+1` | Points | Ordinary Lines | Bound `<=` | Tangents | Center Rays | Extra Inf (`k=1`) | Distinct Lines | Multiplicity Histogram |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 5 | 5 | 4 | 4 | 2 | 1 | 1 | 5 | `{2: 4, 4: 1}` |
| 2 | 9 | 9 | 6 | 6 | 4 | 2 | 0 | 13 | `{2: 6, 3: 4, 4: 3}` |
| 3 | 13 | 13 | 9 | 9 | 6 | 3 | 0 | 25 | `{2: 9, 3: 12, 4: 3, 6: 1}` |
| 4 | 17 | 17 | 12 | 12 | 8 | 4 | 0 | 41 | `{2: 12, 3: 24, 4: 4, 8: 1}` |
| 5 | 21 | 21 | 15 | 15 | 10 | 5 | 0 | 61 | `{2: 15, 3: 40, 4: 5, 10: 1}` |
| 6 | 25 | 25 | 18 | 18 | 12 | 6 | 0 | 85 | `{2: 18, 3: 60, 4: 6, 12: 1}` |
| 7 | 29 | 29 | 21 | 21 | 14 | 7 | 0 | 113 | `{2: 21, 3: 84, 4: 7, 14: 1}` |
| 8 | 33 | 33 | 24 | 24 | 16 | 8 | 0 | 145 | `{2: 24, 3: 112, 4: 8, 16: 1}` |
| 9 | 37 | 37 | 27 | 27 | 18 | 9 | 0 | 181 | `{2: 27, 3: 144, 4: 9, 18: 1}` |
| 10 | 41 | 41 | 30 | 30 | 20 | 10 | 0 | 221 | `{2: 30, 3: 180, 4: 10, 20: 1}` |
| 11 | 45 | 45 | 33 | 33 | 22 | 11 | 0 | 265 | `{2: 33, 3: 220, 4: 11, 22: 1}` |
| 12 | 49 | 49 | 36 | 36 | 24 | 12 | 0 | 313 | `{2: 36, 3: 264, 4: 12, 24: 1}` |

- **Pair Conservation Law (`k >= 1`)**: `3*k*1 + 2*k*(k-1)*3 + k*6 + k*(2*k-1) = 8*k^2 + 2*k = C(4*k+1, 2)`.
- **Explicit Rational `Q^2` Realizations (`x + 2*y + 5*z != 0`)**: `n = 5` gives `4` ordinary lines in `Q^2`; `n = 9` (square + center + 4 directions) gives `6` ordinary lines in `Q^2`.

## 3. Deliverable Manifest (`projects/github/erdos-kucuk-degerler/`)
- `tools/erdos210_boroczky_mod4_eq1_exact.py`: SHA-256 `fd28a287b0be4ce82b4c1ccaaeecaf2d83c317dcef85395b05457bdee594ae95`
- `tests/test_erdos210_boroczky_mod4_eq1_exact.py`: SHA-256 `b0f16df41428da6d729c4988ed1561002f3076ce8718cd753d245643a3918100`
- `formal/Erdos210BoroczkyMod4Eq1Mathlib.lean`: SHA-256 `bc969dc7fa310cf74d902a9e94cf5b5758059c302eb4239374db2d096d6e7e17`
- `formal/Erdos210BoroczkyMod4Eq1UpperBound.lean`: SHA-256 `bc3c85d3347661f07c2d083a1d73e527d214bcea86860ed717e0bea0fef9cc15`
- `patches/erdos210_mod4_eq1_boroczky_fc_upstream.patch`: SHA-256 `c1a38cf5b8db6579ed62ef8870580717ed7e8ffd4847f0fc63d4d118d9b32282`

## 4. External References
- Erdos Problem 210: https://www.erdosproblems.com/210
- Upstream `FormalConjectures/ErdosProblems/210.lean`: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/210.lean
- Upstream `FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean`: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean
- Green & Tao (2013), *On sets defining few ordinary lines*, Discrete Comput. Geom. 50 (2013), 409-468: https://arxiv.org/pdf/1208.4714
- OEIS A003034: https://oeis.org/A003034
- Palomar Registry (`PALOMAR-2026-12-05-000062`): https://github.com/alpalbayrak91-boop/erdos210-palomar
