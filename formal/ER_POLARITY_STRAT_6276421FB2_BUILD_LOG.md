# STRAT-6276421FB2 — Lean 4.36.0 Build Log & Verification Record

- **Paket:** `STRAT-6276421FB2`
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap / Model:** `hortazork` / `Gemini`
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`, harici paket veya `sorry` veya `native_decide` yok)
- **Lake Dizini:** `formal/er_polarity_lake` (`srcDir = ".."`)

## 1. Dosya Bazli SHA-256 ve Derleme Ozeti

| # | Hedef (`lake build <target>`) | Dosya Yolu | Cikis Kodu | Sure | SHA-256 | Aksiyom Profili (`#print axioms`) |
|---|---|---|---|---|---|---|
| 1 | `ErPolarityGf4C4Free` | `formal/ErPolarityGf4C4Free.lean` | `0` | `5.4s` | `19b920a71c1e68a3c3de32dd7fa97798b0dd009ddd821c922ad4c7af2330c74e` | `[propext]` |
| 2 | `ErPolarityGf8C4Free` | `formal/ErPolarityGf8C4Free.lean` | `0` | `10s` | `1c188f8dc1d8f496715f4acf4181f39e6f2822b37886d0cd4d2a8c68f1b80fe8` | `[propext, Classical.choice, Quot.sound]` / `[propext]` |
| 3 | `ErPolarityGf9C4Free` | `formal/ErPolarityGf9C4Free.lean` | `0` | `65s` | `34a04f3e46edf9496a9841360ec5ca12d881786d8efd9f9003baa563ac3f69d6` | `[propext, Classical.choice, Quot.sound]` / `[propext]` |
| 4 | `Er11Pgl3SymmetryBreaking` | `formal/Er11Pgl3SymmetryBreaking.lean` | `0` | `7.1s` | `eab23dd379a27eab66d1e5e9ea25e7478f1a1bd108f9c7102faa03acc898b19d` | `[propext, Quot.sound]` / `[propext]` |
| 5 | `Fc765Fc159PolarityBridge` | `formal/Fc765Fc159PolarityBridge.lean` | `0` | `1.0s` | `a9afca1cb001b9a75694f86051752cf46f8e135a7e875809b5b9c3dc5ee8fc6d` | `[propext, Classical.choice, Quot.sound]` / `[propext, Quot.sound]` / `[propext]` |

## 2. Ham `lake build` Ciktisi (Her Hedef Ayri Ayri)

### 2.1 `lake build ErPolarityGf4C4Free`
```text
Built ErPolarityGf4C4Free (5.4s)
info: ../ErPolarityGf4C4Free.lean:383:0: 'ErPolarityGf4.er4_c4_free' depends on axioms: [propext]
info: ../ErPolarityGf4C4Free.lean:384:0: 'ErPolarityGf4.er4_edge_count' depends on axioms: [propext]
info: ../ErPolarityGf4C4Free.lean:385:0: 'ErPolarityGf4.er4_witness7_indep' depends on axioms: [propext]
Build completed successfully (4 jobs).
returncode = 0
```

### 2.2 `lake build ErPolarityGf8C4Free`
```text
Built ErPolarityGf8C4Free (10s)
info: ../ErPolarityGf8C4Free.lean:514:0: 'ErPolarityGf8.er8_c4_free' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../ErPolarityGf8C4Free.lean:515:0: 'ErPolarityGf8.er8_orth_line_verified' depends on axioms: [propext]
info: ../ErPolarityGf8C4Free.lean:516:0: 'ErPolarityGf8.er8_edge_count' depends on axioms: [propext]
info: ../ErPolarityGf8C4Free.lean:517:0: 'ErPolarityGf8.er8_witness17_indep' depends on axioms: [propext]
Build completed successfully (4 jobs).
returncode = 0
```

### 2.3 `lake build ErPolarityGf9C4Free`
```text
Built ErPolarityGf9C4Free (65s)
info: ../ErPolarityGf9C4Free.lean:546:0: 'ErPolarityGf9.er9_c4_free' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../ErPolarityGf9C4Free.lean:547:0: 'ErPolarityGf9.er9_orth_line_verified' depends on axioms: [propext]
info: ../ErPolarityGf9C4Free.lean:548:0: 'ErPolarityGf9.er9_edge_count' depends on axioms: [propext]
info: ../ErPolarityGf9C4Free.lean:549:0: 'ErPolarityGf9.er9_witness22_indep' depends on axioms: [propext]
Build completed successfully (4 jobs).
EXIT_GF9=0
```

### 2.4 `lake build Er11Pgl3SymmetryBreaking`
```text
Built Er11Pgl3SymmetryBreaking (7.1s)
info: ../Er11Pgl3SymmetryBreaking.lean:786:0: 'Er11Pgl3SymmetryBreaking.er11_c4_free' depends on axioms: [propext, Quot.sound]
info: ../Er11Pgl3SymmetryBreaking.lean:787:0: 'Er11Pgl3SymmetryBreaking.H0_ortho' depends on axioms: [propext]
info: ../Er11Pgl3SymmetryBreaking.lean:788:0: 'Er11Pgl3SymmetryBreaking.H4_ortho' depends on axioms: [propext]
info: ../Er11Pgl3SymmetryBreaking.lean:789:0: 'Er11Pgl3SymmetryBreaking.po3_11_witnesses_valid' depends on axioms: [propext]
info: ../Er11Pgl3SymmetryBreaking.lean:790:0: 'Er11Pgl3SymmetryBreaking.po3_11_transitive_on_V1' depends on axioms: [propext]
info: ../Er11Pgl3SymmetryBreaking.lean:791:0: 'Er11Pgl3SymmetryBreaking.er11_pgl3_symmetry_breaking_reduction' depends on axioms: [propext, Quot.sound]
info: ../Er11Pgl3SymmetryBreaking.lean:792:0: 'Er11Pgl3SymmetryBreaking.er11_witness29_indep' depends on axioms: [propext]
Build completed successfully (4 jobs).
returncode = 0
```

### 2.5 `lake build Fc765Fc159PolarityBridge`
```text
Replayed ErPolarityGf4C4Free
Replayed ErPolarityGf8C4Free
Replayed ErPolarityGf9C4Free
Replayed Er11Pgl3SymmetryBreaking
Built Fc765Fc159PolarityBridge (1.0s)
info: ../Fc765Fc159PolarityBridge.lean:231:0: 'Fc765Fc159PolarityBridge.fc765_fc159_dual_polarity_bridge' depends on axioms: [propext, Quot.sound]
info: ../Fc765Fc159PolarityBridge.lean:232:0: 'Fc765Fc159PolarityBridge.er_polarity_cherry_deficit_identity' depends on axioms: [propext, Quot.sound]
info: ../Fc765Fc159PolarityBridge.lean:233:0: 'Fc765Fc159PolarityBridge.fc765_er4' depends on axioms: [propext]
info: ../Fc765Fc159PolarityBridge.lean:234:0: 'Fc765Fc159PolarityBridge.fc765_er8' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../Fc765Fc159PolarityBridge.lean:235:0: 'Fc765Fc159PolarityBridge.fc765_er9' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../Fc765Fc159PolarityBridge.lean:236:0: 'Fc765Fc159PolarityBridge.fc765_er11' depends on axioms: [propext, Quot.sound]
info: ../Fc765Fc159PolarityBridge.lean:237:0: 'Fc765Fc159PolarityBridge.fc159_er11_from_pgl3_subproblems' depends on axioms: [propext, Quot.sound]
Build completed successfully (12 jobs).
returncode = 0
```

## 3. Yontem Ayrimi (Durustluk Siniri)

- **Evrensel cebirsel ispatlar (tum kanonik izdusal noktalar ve tum q >= 1 uzerinde):**
  - `er4_c4_free`, `er8_c4_free`, `er9_c4_free`, `er11_c4_free` (BAC-CAB vektor carpimi teklik teoremi).
  - `er11_pgl3_symmetry_breaking_reduction` ve `er11_alpha_closure_from_subproblems`.
  - `fc765_extremal_lower_bound`, `fc159_ramsey_lower_bound`, `fc765_fc159_dual_polarity_bridge`.
  - `er_polarity_double_edge_identity`, `er_polarity_cherry_deficit_identity`, `er_polarity_reiman_upper_bound`.
- **Sonlu cekirdek indirgemesi (`rfl` / `decide`, `native_decide` olmadan):**
  - `GF(4)`, `GF(8)`, `GF(9)` cisim aksiyomlari, `u^perp` dogru parametrelemeleri (`er8_orth_line_verified`, `er9_orth_line_verified`), `|V|`, `|Abs|`, `|V1|`, `|V2|`, `|E|` sayimlari.
  - 5 Householder yansima matrisinin (`H0..H4`) ortogonalligi (`H^T H = I_3`, `det = 10 mod 11`) ve 66 dis nokta icin derinlik <= 7 acik kelime sertifikalari (`po3_11_witnesses_valid`, `po3_11_transitive_on_V1`).
  - Bagimsiz kume taniklari: `ER(4)` (7), `ER(8)` (17), `ER(9)` (22), `ER(11)` (29 = `W11 (12) ++ V2_MIS_11 (17)`).
- **Harici cozucu hipotezleri (aksiyom degil, acik hipotez olarak baglanmistir):**
  - `alpha(V2(11)) <= 17` ve `alpha(ER(11) \ N[v0]) <= 27` (harici C++17 MaxCliqueDyn ve Ostergard RDS tam arama sonuclari) `er11_alpha_closure_from_subproblems` ve `fc159_er11_from_pgl3_subproblems` teoremlerinde acik hipotez parametreleridir; Lean icinde kanitsiz aksiyom tanimlanmamistir.

## 4. Bagimsiz Python Dogrulama ve Birim Testi

- `python3 -O tools/verify_strat_6276421fb2_er_polarity.py`: `status = OK` (`exact_alpha_er4 = 7`, `ER(4)/ER(8)/ER(9)/ER(11)` C4-yoklugu, Reiman kiraz acigi `2q(q+1)`, `PO(3, 11)` yorungeleri `66 / 12 / 55`, tanik boyutlari `7 / 17 / 22 / 29`).
- `python3 -m unittest tests/test_strat_6276421fb2_er_polarity_c4_pgl3_fc765_159.py -v`: `Ran 5 tests in 0.244s — OK`.
