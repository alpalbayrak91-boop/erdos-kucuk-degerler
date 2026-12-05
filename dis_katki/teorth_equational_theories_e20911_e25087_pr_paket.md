# Upstream Contribution Package: `teorth/equational_theories` — Order-5 Table 3 (E20911 & Dual E25087)

- **Target Repository:** `https://github.com/teorth/equational_theories`
- **Target Blueprint Section:** `blueprint/src/chapter/order_5.tex` (Table 3: "Unknown whether they admit finite models")
- **Equations:**
  - **Equation 20911:** `x = (y ◇ y) ◇ (((z ◇ x) ◇ x) ◇ z)`
  - **Dual Equation 25087:** `x = (y ◇ (x ◇ (x ◇ y))) ◇ (z ◇ z)`
- **Scope & Honesty Statement:** This package does **not** claim a full finite-triviality proof for all cardinalities or an explicit finite model; E20911 and E25087 therefore remain open in Table 3 for `|M| >= 18` and for general infinite models. It provides independently verified Lean 4 structural obstruction theorems and an exhaustive finite exclusion up to `|M| <= 17`.

## 1. Formally Verified Lean 4 Structural Invariants (Zero `sorry`, Zero `decide`)

Two self-contained Pure-Init Lean 4.36.0 modules (verified with `lean` and `leanchecker`):

1. `formal/EqOrder5E20911UnipotentCycleObstruction.lean` (31 theorems, axioms subset of `{propext, Quot.sound}`, zero `Classical.choice`, zero `decide`):
   - Finite pigeonhole from finite list cover (`finPigeonhole_of_list_cover`)
   - Universal finite right-cancellativity (`e20911_finite_right_cancel`)
   - Universal finite unipotence (`e20911_finite_unipotent`: `y ◇ y = e`)
   - Universal finite right identity (`e20911_finite_right_identity`: `v ◇ e = v`)
   - Universal 1-, 2-, and 3-cycle impossibility for `sigma(x) = ((a ◇ x) ◇ x) ◇ a`
   - Deductive triviality for all magmas of order `|M| <= 5` (`e20911_no_model_fin5`, `e25087_no_model_fin5`)
2. `formal/EqOrder5E20911Universal4CycleObstruction.lean` (zero axioms — not even `propext` or `Quot.sound`):
   - `e20911_finite_no_4cycle`: In **every** finite E20911 magma of **any** cardinality, `sigma^4(x) = x → x = e`.
   - `e25087_finite_no_4cycle`: Dual universal 4-cycle obstruction for E25087.
   - Consequence: Every non-identity cycle of `sigma` in a finite model of E20911 (or dual E25087) has length `>= 5`.

## 2. Exhaustive Finite Model Exclusion (`2 <= |M| <= 17`)

- `n = 2..15`: Independently verified with both pure Python/C++17 cycle-reduced backtracking (`tools/verify_e20911_cycle_obstruction_sat.py`, 0 models, 403,276 nodes at `n = 15`) and CaDiCaL SAT (`tools/verify_e20911_cadical_n17.py`).
- `n = 16`: All 8 partitions with parts `>= 4` (and all 5 partitions with parts `>= 5`) proved `UNSAT` by CaDiCaL (~8.4s total).
- `n = 17`: All 11 partitions with parts `>= 4` (and all 6 partitions with parts `>= 5`: `(5,5,6), (5,11), (6,10), (7,9), (8,8), (16,)`) proved `UNSAT` by CaDiCaL (~44s total).
- Conclusion: Any nontrivial finite model of E20911 or E25087 must have cardinality **`|M| >= 18`** (exceeding the order-17 minimum model size benchmark noted in `order_5.tex`).
- Additionally, no nontrivial commutative linear/affine model (`x ◇ y = ax + by + c`) exists over any ring (forces `2 = 1` or `0 = 1`).

## 3. Reproduction Commands

```bash
lean -o EqOrder5E20911UnipotentCycleObstruction.olean formal/EqOrder5E20911UnipotentCycleObstruction.lean
lean -o EqOrder5E20911Universal4CycleObstruction.olean formal/EqOrder5E20911Universal4CycleObstruction.lean
python3 -m unittest tests/test_e20911_cycle_obstruction_sat.py tests/test_e20911_cadical_n17.py -v
python3 tools/verify_e20911_cadical_n17.py --min-n 2 --max-n 17 --min-part 5
```

## 4. AI Disclosure & Dual Independent Verification

AI tools (Gemini) assisted with proof discovery, Lean formalization, SAT encoding, and independent COI=0 referee verification across two separate research accounts (`alpess758` Carbon implementation; `gugilokan7` independent COI=0 verification and extension to universal 4-cycle Lean proof + `n <= 17` CaDiCaL SAT closure). All Lean proofs were checked directly by Lean 4.36.0 and `leanchecker`.
