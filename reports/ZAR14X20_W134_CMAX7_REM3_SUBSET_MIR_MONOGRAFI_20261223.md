# Zarankiewicz z(14, 20; 3, 3) at w = 134, c_max = 7 (Remaining 3 Profiles): PR #70 COI=0 Audit and Subset-Pair-MIR Barrier-Breaking Closures

- **Author:** Alp Albayrak (Istanbul, Turkiye; ORCID 0009-0008-9737-4477)
- **Package:** `ZAR14X20-W134-CMAX7-REM3-FINAL-20261223`
- **Topic:** `KONU-3-LEAN4-META-DENETIM`
- **Date:** 2026-12-21
- **Repository:** `alpalbayrak91-boop/erdos-kucuk-degerler`

## 1. Component 1 — COI=0 Independent Audit of PR #70

We independently cloned `alpalbayrak91-boop/erdos-kucuk-degerler` branch `feat/ZAR14X20-W134-CMAX7-REM4-N7LE16-COI0-20261222` (PR #70, commit `6710f0188ded143169ea2f461a88f6edda6c3063`) into a clean temporary directory and executed all three verification gates:

- `python3 -O tools/verify_zar14x20_w134_cmax7_rem4_n7le16_20261222.py`: **VERIFIED_OK** (`exit 0`, `55.982s`, `profiles_closed=1`, `stage1_k2_steps=7`, `stage2_k3_steps=1`, `stage2_k3_orbits=17`, `stage3_direct_orbits=26`, `stage3_lazy_orbits=17`, `unique_k4_certs=431`, `forbidden_child_refs=690`, `chain_b: 1827 -> 1828/1857`).
- `lean --trust=0 -DwarningAsError=true formal/Zar14x20W134Cmax7Rem4N7Le16Closure20261222.lean`: **PASS** (`exit 0`, `2.435s`, 8/8 theorems, zero custom axioms, zero `sorry`).
- `python3 -m unittest -v tests/test_zar14x20_w134_cmax7_rem4_n7le16_20261222.py`: **FAIL (1/5)** (`exit 1`, `99.421s`). Tests 1–4 passed; `test_05_hygiene_no_assert_no_ascii36` failed because line 12 of `formal/Zar14x20W134Cmax7Rem4N7Le16Closure20261222.lean` contains the literal string in a header docstring comment, which also caused GitHub CI `proofgate-erdos-ci` (`runs/50846714460`, `runs/50846697274`) to fail (`Ran 1395 tests in 464.964s — FAILED (failures=1, skipped=15)`).

Audit verdict was posted at `https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/pull/70#issuecomment-7919590943`: approval is withheld until the 1-line docstring fix turns CI green, preserving strict COI=0 independence.

## 2. Component 2 — Subset-Pair-MIR (`S`-Restricted Pair-Degree MIR)

Plain Pair-Degree-24 MIR (`sum_{j : r1,r2 in c_j} (|c_j| - 2) <= 24 - used`) uses the full complement `S = [14] \ {r1, r2}`, where every weight-7 column contributes the constant `5`. By restricting the double-counting sum to any structured row subset `S` (single Venn cells, fixed-column supports, or fixed-column complements):

$$\sum_{j : r_1, r_2 \in c_j} |c_j \cap (S \setminus \{r_1, r_2\})| \le \sum_{r_3 \in S \setminus \{r_1, r_2\}} \max(0, 2 - \mathrm{cov}(r_1, r_2, r_3)) =: B(r_1, r_2; S),$$

and applying integer Mixed-Integer Rounding (`mirNat(u, B % u, v)` for `u in {2, 3, 4}`, `2 <= B <= 12`), columns of the same weight `7` receive distinct non-trivial coefficients and tighter moduli `B`. Soundness is formally proved in `formal/Zar14x20W134Cmax7Rem3SubsetMir20261223.lean` via the universal theorem `subset_pair_double_counting_soundness` combined with `mir_weighted_sum_soundness` and `aggregated_subset_pair_mir_soundness`.

## 3. Certified Breakthroughs on the Remaining 3 `c_max = 7` Profiles

All certificates are pure-integer Farkas duals (`data/zar14x20_w134_cmax7_rem3_subset_mir_certs_20261223.json.xz.b64`), independently replayed in `python3 -O` using Python stdlib only:

1. **`7:14, 6:6` — Complete Elimination of `ov(6, 6) = 5` (9/9 orbits CLOSED):**
   Previously reported open at `k=3 -> k=4` plain Pair24-MIR in PR #70. Subset-Pair-MIR closes all **9/9 `(6,6,6)` orbits** with `ov(6,6) = 5` (`6` direct `k=3` Subset-Pair-MIR + `3` lazy `k=3 -> k=4` Subset-Pair-MIR with `103` unique canonical `k=4` certificates), permanently narrowing `6_6` from `{0..5}` to `{0,1,2,3,4}` and collapsing the `(6,6,6)` base-orbit space of `7:14, 6:6` to **43 orbits**.
2. **`7:15, 6:4, 5:1` — Complete `ov(5,7) = 5` (9/9) & `ov(6,7) = 5` (18/18) + 6/17 Direct `k=3` `ov(7,7) = 5` Closures:**
   Closes `ov(5,7) = 5` (`9/9`) and `ov(6,7) = 5` (`18/18`), and refutes **6/17** `ov(7,7) = 5` `(7,7,5)` orbits directly at `k=3` Subset-Pair-MIR — including `orb[5] = (4,1,0,2,0,2,5,0)`, which previously stalled at `k=3 -> k=4` plain Pair24-MIR in PR #70.
3. **`7:16, 6:2, 5:2` — Complete `ov(7,7) = 5` (17/17) + Barrier-Breaking Closure of PR #70 Stalling Orbits `orb[7]` & `orb[8]`:**
   Closes `ov(7,7) = 5` (`17/17`) and certifies full lazy `k=3 -> k=4` Subset-Pair-MIR closures of `orb[7] = (0,3,4,1,4,1,1,0)` and `orb[8] = (0,3,5,0,3,2,1,0)` (`83` unique canonical `k=4` certificates), proving Subset-Pair-MIR strictly breaks the plain Pair24-MIR `k=3 -> k=4` LP barrier on `7:16, 6:2, 5:2`.

## 4. Exact Measured Remaining Boundary (Negative Findings)

- **`7:15, 6:4, 5:1` `ov(7,7) = 5`:** Full batched `k=3 -> k=4` Subset-Pair-MIR closes `12/17` orbits (`6` direct + `6` lazy, `709` unique `k=4` configs, `541.46s`), then genuinely stalls with **5/17** open orbits (`rnd 18: new_k4 = 0, forb = 0`).
- **`7:14, 6:6` `ov(6,7) = 5` & `ov(7,7) = 5`:** Batched `k=3 -> k=4` Subset-Pair-MIR closes `9/18` (`ov(6,7)=5`) and `9/17` (`ov(7,7)=5`), then stalls at `9/18` and `8/17` open orbits.
- **Exact Single-Row-156 + MIR:** Adding exact per-row `C(c_j - 1, 2)` + MIR (`u in {5, 10, 15}`) on top of Subset-Pair-MIR closed `0` additional orbits on `7:14, 6:6` `ov(6,7) = 5` (`7/18 -> 7/18`).
- **Raw `14 x 20` Matrix SAT (`CaDiCaL`):** Direct `x_{r,c}` CNF (`20,368` vars, `39,422` clauses) on `7:16,6:2,5:2` `orb[7]` timed out at `10s`.
- **`k=4 -> k=5` Pair24-MIR Probe:** On the first surviving `k=4` child `(7,6,6,5)` of `7:16,6:2,5:2` `orb[7]`, `k=5` Pair24-MIR refuted **10/10** tested `supp4` variables in `6.00s` (`0.60s/LP`), identifying **batched `k=4 -> k=5` Subset-Pair-MIR** (or column-pool Pure-RUP LRAT on the surviving `k=4` children) as the exact next step to close Chain B `1,828 -> 1,831 / 1,857`.
