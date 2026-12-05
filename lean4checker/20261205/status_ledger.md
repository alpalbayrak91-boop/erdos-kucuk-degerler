# lean4checker Canli .olean Yeniden Oynatma Defteri (2026-12-05)

- **Paket**: `STRAT-304E88E842` | **Konu**: `KONU-4-ONCU-ARGE-VITRIN` | **Hesap**: `gugilokan7`
- **alp-bulut PATH Ikilisi**: `/usr/local/bin/lean4checker` (wrapper sha256: `66a703ff970a949de5b43ae03554a3c162fa23e4fda0575cb44ba917a56df566`)
- **Surum**: `lean4checker (built-in Lean 4 leanchecker; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); sha256=2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798)`
- **Bit-Bit Eslesen Lean 4.36.0 `leanchecker` SHA-256 (alp-bulut == Colab)**: `2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798`
- **Yeniden Oynatma Ortami**: Google Colab Pro/Ultra CPU (`4ef178cca1c8`, alp-bulut CPU doyurulmadi)
- **Sonuc Ozeti**: 4/5 `KANITLI`, 1/5 `TASLAK_ONERI`

| Modul | Kaynak | `.olean` SHA-256 (ilk 16) | `--lean4checker-module` Exit | Sure (s) | `lean4checker -v` Exit | Sure (s) | Durum | Log |
|---|---|---|---:|---:|---:|---:|---|---|
| `Lean4MetaAuditPreludeSample` | `existing_lean_compiled_on_colab_v4360` | `53de3b3fb6823cc1` | `0` | 1.385 | `0` | 0.49 | **KANITLI** | `lean4checker/20261205/logs/Lean4MetaAuditPreludeSample.log` |
| `Lean4MetaAuditPureInitSample` | `existing_lean_compiled_on_colab_v4360` | `b16ccee98c166b47` | `0` | 112.568 | `0` | 0.454 | **KANITLI** | `lean4checker/20261205/logs/Lean4MetaAuditPureInitSample.log` |
| `Lean4MetaAuditCleanSample` | `existing_lean_compiled_on_colab_v4360` | `13c53c822660bca7` | `0` | 139.92 | `0` | 0.923 | **KANITLI** | `lean4checker/20261205/logs/Lean4MetaAuditCleanSample.log` |
| `Lean4MetaAudit` | `preexisting_olean_from_alp_bulut_v4360` | `56525c7a1b2c5b48` | `0` | 139.807 | `0` | 0.609 | **KANITLI** | `lean4checker/20261205/logs/Lean4MetaAudit.log` |
| `Erdos21And573` | `preexisting_olean_from_alp_bulut_v4370rc1_mismatch_check` | `1ded2c9cd9f2bb57` | `2` | 0.918 | `1` | 0.284 | **TASLAK_ONERI** | `lean4checker/20261205/logs/Erdos21And573.log` |
