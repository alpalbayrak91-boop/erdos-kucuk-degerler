# Kissat 4.0.2-1 Kurulumu, `hub_sandbox_python` Entegrasyonu ve Canlı SAT/UNSAT Doğrulama Kanıtı

- **Paket Kodu:** `STRAT-D876FF848B`
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap:** `gugilokan7`
- **Tarih (UTC):** `2026-12-05`
- **Bağlam:** Eylem `95617` ve `95025` kapsamında `alp-bulut` üzerinde `/usr/bin/cadical` (`sc2021`) dışında `kissat` ikilisinin standart `PATH` ve `hub_sandbox_python` içinde bulunmadığı raporlanmıştı.
- **Maliyet:** `0.0000 USD`

## 1. Kök Neden ve Uygulanan Kurulum

1. **`alp-bulut` Host:** `kissat` (`4.0.2-1 debian`, ELF 64-bit x86-64, yalnızca `libm.so.6` ve `libc.so.6` dinamik bağımlılıkları) yalnızca `/home/alp/.local/bin/kissat` altında bulunuyordu; `/usr/local/bin/kissat` ve `/usr/bin/kissat` yoktu. Bu nedenle etkileşimsiz kabuklar ve servisler standart `PATH=/usr/local/bin:/usr/bin:/bin` içinde `kissat` bulamıyordu.
   - Uygulanan komut: `sudo install -m 0755 /home/alp/.local/bin/kissat /usr/local/bin/kissat`
2. **`hub_sandbox_python` Docker Kapsayıcısı:** `/home/alp/workspace/agent-hub/app/hub_core.py` içindeki `sandbox_python` yöntemi sabitlenmiş `python@sha256:5e2bdb1b0d542d5039cffb8181c65930093949194a65c365dfb1b0fe13a4fa5b` imajını `--network none --read-only --cap-drop ALL --security-opt no-new-privileges` ile çalıştırıyor ve SAT çözücü ikililerini bağlamıyordu.
   - Yedek alındı: `/home/alp/workspace/agent-hub/app/hub_core.py.bak-20261205-strat-d876ff848b`
   - `sandbox_python` içine yalnızca salt-okunur (`:ro`) bağlama eklendi:
     - `/usr/local/bin/kissat:/usr/local/bin/kissat:ro`
     - `/usr/bin/cadical:/usr/bin/cadical:ro`
   - `agent-hub/app/test_hub.py` çalıştırıldı: `Ran 15 tests in 1.243s — OK`.
   - `alplab-hub.service` yeniden başlatıldı ve `active (running)` doğrulandı.

## 2. Doğrulanmış İkili Yolları, Sürümleri ve SHA-256 Özetleri

| Çözücü | Ortam | İkili Yolu | Sürüm (`--version`) | Boyut (Bayt) | SHA-256 |
| --- | --- | --- | --- | ---: | --- |
| Kissat (birincil) | `alp-bulut` host & `hub_sandbox_python` | `/usr/local/bin/kissat` | `4.0.2-1` | `977248` | `9c09d94671e9bf8065ec3e10df1bad6e80ff8cedca686cc8b8fec23b05f6583f` |
| Kissat (kaynak kopya) | `alp-bulut` host | `/home/alp/.local/bin/kissat` | `4.0.2-1` | `977248` | `9c09d94671e9bf8065ec3e10df1bad6e80ff8cedca686cc8b8fec23b05f6583f` |
| CaDiCaL (yedek / fallback) | `alp-bulut` host & `hub_sandbox_python` | `/usr/bin/cadical` | `sc2021` (`1.5.3-2`) | `664648` | `c6de62662723ec4a7426c5ca2bc9bfb04c60aad81a423957e3cd1ffadd0f8aa7` |

## 3. Canlı Koşu Logları

### 3.1. `alp-bulut` Host Canlı Koşu (`dc_shell`)

```text
=== HOST KISSAT VERSION ===
4.0.2-1
=== HOST KISSAT SAT ===
s SATISFIABLE
v 1 2 3 0
EXIT_SAT=10
=== HOST KISSAT UNSAT ===
s UNSATISFIABLE
EXIT_UNSAT=20
=== HOST CADICAL SAT ===
s SATISFIABLE
v 1 2 3 0
EXIT_CAD_SAT=10
=== HOST CADICAL UNSAT ===
s UNSATISFIABLE
EXIT_CAD_UNSAT=20
```

### 3.2. `hub_sandbox_python` Canlı Koşu (`job_id=STRAT-D876FF848B-kissat-live-verify3`, `exit_code=0`)

```text
=== KISSAT ===
which: /usr/local/bin/kissat
size: 977248
sha256: 9c09d94671e9bf8065ec3e10df1bad6e80ff8cedca686cc8b8fec23b05f6583f
version: 4.0.2-1
=== CADICAL ===
which: /usr/bin/cadical
size: 664648
sha256: c6de62662723ec4a7426c5ca2bc9bfb04c60aad81a423957e3cd1ffadd0f8aa7
version: sc2021
--- kissat SAT (rc=10) ---
s SATISFIABLE
v 1 2 3 0
--- kissat UNSAT (rc=20) ---
s UNSATISFIABLE
--- cadical SAT (rc=10) ---
s SATISFIABLE
v 1 2 3 0
--- cadical UNSAT (rc=20) ---
s UNSATISFIABLE
```

## 4. Tekrarlanabilir Sürücü ve Yedek (Fallback) Kararı

- `tools/kissat_solver_probe.py`: Önce `kissat` ikilisini arar (`PATH`, `/usr/local/bin/kissat`, `/usr/bin/kissat`, `~/.local/bin/kissat`), yalnızca erişilemezse otomatik olarak `/usr/bin/cadical` yedeğine düşer.
- `tests/test_kissat_solver_probe.py`: Birincil `kissat` SAT/UNSAT doğrulamasını ve `kissat` yokken `cadical` fallback davranışını birim testle doğrular.
