# Zenodo Draft Package: Asymmetric Depth n <= 10 Census & Theorem 5.1 Clamped Repair

This directory is a staging draft prepared under `PAKET-K12-ASYM-N10-COI0-HAKEM-20261207` (COI=0 referee: `gugilokan7`, Neon). It has **not** been uploaded to Zenodo.

## Contents
- `asymmetric_depth_n10_thm51_repair_note.md`: Self-contained technical note covering the Jajcayova-Pastorek (`arXiv:2612.05515v1`) Theorem 5.1 counterexamples, Corollary 4 non-monotonicity window, clamped repair, exhaustive `n = 2..10` census, `n_min(3) = 11`, and Lean 4.36.0 scope.
- `zenodo_metadata.json`: Ready-to-review Zenodo deposit metadata (CC-BY-4.0, related identifiers, AI disclosure).

## Local Reproduction Commands
```bash
lean --trust=0 -DwarningAsError=true formal/AsymmetricDepthTranspositionLawsAndThm51Repair.lean
python3 -O -m unittest -v tests/test_asymmetric_depth_n10_census_and_thm51_repair.py
python3 -O tools/asymmetric_depth_n10_census_and_thm51_repair.py --full-n10
python3 -O oeis_hakem/verify_asym_depth_n10_coi0_gugilokan7.py
```

## Pre-Release Checklist
- [x] Lean 4.36.0 `--trust=0 -DwarningAsError=true` verified (0 `sorryAx`).
- [x] Neon COI=0 clean-room verification of `n = 2..10` (12,293,433 graphs) and `n = 11` witnesses.
- [ ] Carbon independent referee verification of the 5 OEIS candidates (`OEIS-32140-117ED8-1..5`) for `IKILI_ONAYLI`.
- [ ] Final human approval by Alp before Zenodo deposit / DOI minting.
