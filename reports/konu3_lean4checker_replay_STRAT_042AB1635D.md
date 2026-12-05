# KONU-3 Lean 4 `lean4checker` Canli `.olean` Yeniden Oynatma Raporu (`STRAT-042AB1635D`)

- **Paket:** `STRAT-042AB1635D` | **Konu:** `KONU-3-LEAN4-META-DENETIM` / `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap:** `gugilokan7` | **Tarih:** `2026-12-05T17:32:04Z` | **Maliyet:** `0.0000 USD`

## 1. `lean4checker --version` ve SHA-256 Dogrulamasi

- **PATH yolu:** `/usr/local/bin/lean4checker`
- **Wrapper SHA-256:** `66a703ff970a949de5b43ae03554a3c162fa23e4fda0575cb44ba917a56df566`
- **Resmi Lean 4.36.0 `leanchecker` ikili yolu:** `/home/alp/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker`
- **Resmi `leanchecker` SHA-256:** `2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798`
- **Upstream durumu:** `leanprover/lean4checker` GitHub deposu `archived=true` (`pushed_at=2026-03-25T00:16:56Z`, `releases=[]`) olup `leanprover/lean4` PR #11887 ile yerlesik `leanchecker` olarak birlestirilmistir.
- **Canli `lean4checker --version` ciktisi:**
  ```text
  lean4checker (built-in Lean 4 leanchecker; Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); sha256=2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798)
  ```

## 2. Yeniden Oynatilan Modul Listesi ve PASS/FAIL Sonuclari

| Modul | Kip | Durum | Cikis Kodu | Not / Kanit |
| --- | --- | --- | --- | --- |
| `Lean4MetaAuditCleanSample` | `lean4_meta_audit_gate.py --lean4checker-module` (`--fresh`) | **PASS** | `0` (`gate_exit_code=0`, `passed=true`) | 3/3 `GECTI_GENEL_KOSULSUZ`, `manifest_sha256=e7645ee939407d418286b7158f088aeeee0296a8da33d40356fcbae4c75d6931` |
| `Lean4MetaAudit` | `lean4checker -v` | **PASS** | `0` (`5.969s`) | `replaying Lean4MetaAudit` |
| `Lean4MetaAuditCleanSample` | `lean4checker -v` | **PASS** | `0` (`2.527s`) | `replaying Lean4MetaAuditCleanSample` |
| `Lean4MetaAuditTests` | `lean4checker -v` | **PASS** | `0` (`2.813s`) | `replaying Lean4MetaAuditTests` |
| `Konu3Lean4CheckerReplayWitness` | `lean4checker -v` (saf Init, `n >= 4` tanigi) | **PASS** | `0` | `replaying Konu3Lean4CheckerReplayWitness` (`n=3 Delta=-2` iddiasi yok) |
| `G_tri_L_closed_form` | `lean4checker -v` | **PASS** | `0` | `replaying G_tri_L_closed_form` |
| `CorruptNegativeControl` | `lean4checker -v` (bozuk `.olean` negatif kontrolu) | **FAIL** (beklenen) | `1` (`1.252s`) | Asagida tam hata metni |

## 3. FAIL Hata Metni (Negatif Kontrol)

Gercek KONU-3 modullerinin hicbirinde beklenmeyen FAIL olusmamistir. Bozuk `.olean` basligiyla yapilan negatif kontrol beklenen sekilde FAIL donmustur:

```text
leanchecker found a problem in CorruptNegativeControl
uncaught exception: failed to read file '/tmp/k3_corrupt_olean_3p2hvbqk/CorruptNegativeControl.olean', invalid header
```

## 4. Test ve Bulgu Notlari

- `erdos-kucuk-degerler`: `python3 -m unittest -v tests/test_konu3_lean4checker_replay_audit.py` -> `Ran 4 tests in 9.269s, OK`.
- `proofgate`: `python3 -m unittest -v tests/test_lean4_meta_audit_gate.py` -> `Ran 13 tests in 4.737s, OK`.
- **Olumsuz bulgu 1 (`leanchecker --help`):** `/home/alp/.elan/bin/leanchecker --help` Lean 4.36.0'da `Segmentation fault` vermektedir; `/usr/local/bin/lean4checker` sarmalayicisi `--help` ve `--version` bayraklarini guvenli sekilde yakalar.
- **Olumsuz bulgu 2 (`lean4_meta_audit_gate.py` `LEAN_PATH`):** `run_lean4checker_fresh` fonksiyonu `args.lean_path` degerini alt surece aktarmadigi icin `--lean4checker-module` cagrisinda `LEAN_PATH` ortam degiskeninin disaridan verilmesi gerekir.
