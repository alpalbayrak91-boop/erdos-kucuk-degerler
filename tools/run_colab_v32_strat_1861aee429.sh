#!/usr/bin/env bash
set -u
export PATH="/home/alp/.local/bin:$PATH"
EKD="/home/alp/workspace/agent-hub/projects/erdos-kucuk-degerler"
OUT_DIR="$EKD/data/verified_witnesses"
mkdir -p "$OUT_DIR"
LOG="/tmp/colab_v32_strat_1861aee429.log"
SESS_SH="shannon_v32_1861"
SESS_RM="ramsey_v32_1861"

exec > "$LOG" 2>&1
echo "=== START_V32 $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="

USAGE_BEFORE=$(colab usage 2>&1)
echo "$USAGE_BEFORE"
CU_BEFORE=$(echo "$USAGE_BEFORE" | grep -oP 'Current balance:\s*\K[0-9.]+' || echo "0")
echo "CU_BEFORE=$CU_BEFORE"

echo "=== CREATING TWO HIGH-MEM 8-vCPU COLAB PRO/ULTRA SESSIONS ==="
timeout 90 colab new -s "$SESS_SH" --high-mem > /tmp/sh_v32_new.log 2>&1; RC_SH=$?
cat /tmp/sh_v32_new.log
if [ $RC_SH -ne 0 ]; then
  echo "=== HIGH-MEM FAILED FOR SHANNON; FALLING BACK TO STANDARD CPU ==="
  timeout 90 colab new -s "$SESS_SH"; RC_SH=$?
fi

timeout 90 colab new -s "$SESS_RM" --high-mem > /tmp/rm_v32_new.log 2>&1; RC_RM=$?
cat /tmp/rm_v32_new.log
if [ $RC_RM -ne 0 ]; then
  echo "=== HIGH-MEM FAILED FOR RAMSEY; FALLING BACK TO STANDARD CPU ==="
  timeout 90 colab new -s "$SESS_RM"; RC_RM=$?
fi
echo "NEW_RC: SH=$RC_SH RM=$RC_RM"

echo "=== INSTALLING ORTOOLS IN PARALLEL ==="
(colab install -s "$SESS_SH" ortools || colab install -s "$SESS_SH" ortools) > /tmp/sh_v32_inst.log 2>&1 &
PID_I1=$!
(colab install -s "$SESS_RM" ortools || colab install -s "$SESS_RM" ortools) > /tmp/rm_v32_inst.log 2>&1 &
PID_I2=$!
wait $PID_I1; RC_I1=$?
wait $PID_I2; RC_I2=$?
echo "INST_RC: SH=$RC_I1 RM=$RC_I2"
sleep 4

echo "=== RUNNING SHANNON v32 AND RAMSEY v32 LIVE ON COLAB IN PARALLEL ==="
T_SH0=$(date +%s)
colab exec -s "$SESS_SH" -f "$EKD/tools/shannon_c7_5_v32_strat_1861aee429.py" --timeout 0 > /tmp/sh_v32_out.txt 2>&1 &
PID_R1=$!
T_RM0=$(date +%s)
colab exec -s "$SESS_RM" -f "$EKD/tools/ramsey_r3_10_v32_strat_1861aee429.py" --timeout 0 > /tmp/rm_v32_out.txt 2>&1 &
PID_R2=$!
wait $PID_R1; RC_R1=$?
T_SH1=$(date +%s)
wait $PID_R2; RC_R2=$?
T_RM1=$(date +%s)
echo "EXEC_RC: SH=$RC_R1 (wall=$((T_SH1-T_SH0))s) RM=$RC_R2 (wall=$((T_RM1-T_RM0))s)"

echo "=== STOPPING ONLY OUR TWO COLAB SESSIONS ==="
colab stop -s "$SESS_SH" || true
colab stop -s "$SESS_RM" || true
sleep 3

USAGE_AFTER=$(colab usage 2>&1)
echo "$USAGE_AFTER"
CU_AFTER=$(echo "$USAGE_AFTER" | grep -oP 'Current balance:\s*\K[0-9.]+' || echo "0")
ACTIVE_AFTER=$(echo "$USAGE_AFTER" | grep -oP 'Active assignments:\s*\K[0-9]+' || echo "0")
echo "CU_AFTER=$CU_AFTER ACTIVE_AFTER=$ACTIVE_AFTER"

echo "=== EXTRACTING JSON & WRITING SHA256 ==="
python3 - "$CU_BEFORE" "$CU_AFTER" "$ACTIVE_AFTER" "$RC_R1" "$RC_R2" "$OUT_DIR" "$((T_SH1-T_SH0))" "$((T_RM1-T_RM0))" << 'PYEOF'
import hashlib, json, pathlib, sys

cu_before = float(sys.argv[1])
cu_after = float(sys.argv[2].strip('"'))
active_after = int(sys.argv[3])
rc_sh = int(sys.argv[4])
rc_rm = int(sys.argv[5])
out_dir = pathlib.Path(sys.argv[6])
wall_sh = int(sys.argv[7])
wall_rm = int(sys.argv[8])

cu_used = round(max(0.0, cu_before - cu_after), 4)
monthly_pool = 1800.0
idle_pct = round(100.0 * cu_after / monthly_pool, 2)

def save_one(raw_path, out_name, sess_name, rc, wall_s):
    txt = pathlib.Path(raw_path).read_text(errors="replace")
    if "===JSON_START===" not in txt or "===JSON_END===" not in txt:
        print(f"ERROR: JSON markers missing in {raw_path}; tail:\n{txt[-1200:]}")
        return False
    blob = txt.split("===JSON_START===")[1].split("===JSON_END===")[0].strip()
    data = json.loads(blob)
    cpu_cnt = data.get("environment", {}).get("cpu_count", 0)
    data["colab_telemetry"] = {
        "session_name": sess_name,
        "runtime": f"Colab Pro/Ultra High-RAM CPU ({cpu_cnt} vCPU)",
        "exit_code": rc,
        "client_wall_s": wall_s,
        "cu_balance_before": cu_before,
        "cu_balance_after": cu_after,
        "cu_used_combined_dual_run": cu_used,
        "monthly_pool_cu": monthly_pool,
        "idle_capacity_pct_after": idle_pct,
        "active_sessions_after": active_after,
        "external_spend_usd": 0.0,
    }
    out_path = out_dir / out_name
    encoded = (json.dumps(data, indent=2) + "\n").encode("utf-8")
    out_path.write_bytes(encoded)
    sha = hashlib.sha256(encoded).hexdigest()
    (out_dir / (out_name + ".sha256")).write_text(f"{sha}  {out_name}\n")
    print(f"WROTE {out_name} ({len(encoded)} bytes, sha256={sha})")
    return True

ok1 = save_one("/tmp/sh_v32_out.txt", "strat_1861aee429_shannon_c7_5_v32_colab_live.json", "shannon_v32_1861", rc_sh, wall_sh)
ok2 = save_one("/tmp/rm_v32_out.txt", "strat_1861aee429_ramsey_r3_10_v32_colab_live.json", "ramsey_v32_1861", rc_rm, wall_rm)
print("EXTRACT_STATUS:", ok1, ok2)
PYEOF

echo "=== DONE_V32 $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="
