#!/usr/bin/env bash
set -u
export PATH="/home/alp/.local/bin:$PATH"
EKD="/home/alp/workspace/agent-hub/projects/erdos-kucuk-degerler"
OUT_DIR="$EKD/data/verified_witnesses"
mkdir -p "$OUT_DIR"
LOG="/tmp/colab_v30_strat_892b580800.log"
SESS_SH="shannon_v30_892b"
SESS_RM="ramsey_v30_892b"

exec > "$LOG" 2>&1
echo "=== START $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="

USAGE_BEFORE=$(colab usage 2>&1)
echo "$USAGE_BEFORE"
CU_BEFORE=$(echo "$USAGE_BEFORE" | grep -oP 'Current balance:\s*\K[0-9.]+' || echo "0")
echo "CU_BEFORE=$CU_BEFORE"

echo "=== CREATING L4 GPU (RAMSEY) AND T4 HIGH-MEM GPU (SHANNON) SESSIONS SEQUENTIALLY ==="
timeout 90 colab new -s "$SESS_RM" --gpu L4 > /tmp/rm_new.log 2>&1; RC_RM=$?
cat /tmp/rm_new.log
if [ $RC_RM -ne 0 ]; then
  echo "=== L4 FAILED FOR RAMSEY; FALLING BACK TO T4 HIGH-MEM ==="
  timeout 90 colab new -s "$SESS_RM" --gpu T4 --high-mem; RC_RM=$?
fi
timeout 90 colab new -s "$SESS_SH" --gpu T4 --high-mem > /tmp/sh_new.log 2>&1; RC_SH=$?
cat /tmp/sh_new.log
if [ $RC_SH -ne 0 ]; then
  echo "=== T4 HIGH-MEM FAILED FOR SHANNON; FALLING BACK TO T4 ==="
  timeout 90 colab new -s "$SESS_SH" --gpu T4; RC_SH=$?
fi
echo "NEW_RC: SH=$RC_SH RM=$RC_RM"

echo "=== INSTALLING ORTOOLS IN PARALLEL ==="
colab install -s "$SESS_SH" ortools > /tmp/sh_v30_inst.log 2>&1 &
PID_I1=$!
colab install -s "$SESS_RM" ortools > /tmp/rm_v30_inst.log 2>&1 &
PID_I2=$!
wait $PID_I1; RC_I1=$?
wait $PID_I2; RC_I2=$?
echo "INST_RC: SH=$RC_I1 RM=$RC_I2"

echo "=== RUNNING SHANNON v30 AND RAMSEY v30 LIVE ON COLAB GPU IN PARALLEL ==="
colab exec -s "$SESS_SH" -f "$EKD/tools/shannon_c7_5_v30_strat_892b580800.py" --timeout 0 > /tmp/sh_v30_out.txt 2>&1 &
PID_R1=$!
colab exec -s "$SESS_RM" -f "$EKD/tools/ramsey_r3_10_v30_strat_892b580800.py" --timeout 0 > /tmp/rm_v30_out.txt 2>&1 &
PID_R2=$!
wait $PID_R1; RC_R1=$?
wait $PID_R2; RC_R2=$?
echo "EXEC_RC: SH=$RC_R1 RM=$RC_R2"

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
python3 - "$CU_BEFORE" "$CU_AFTER" "$ACTIVE_AFTER" "$RC_R1" "$RC_R2" "$OUT_DIR" << 'PYEOF'
import hashlib, json, pathlib, sys

cu_before = float(sys.argv[1])
cu_after = float(sys.argv[2].strip('"'))
active_after = int(sys.argv[3])
rc_sh = int(sys.argv[4])
rc_rm = int(sys.argv[5])
out_dir = pathlib.Path(sys.argv[6])

cu_used = round(max(0.0, cu_before - cu_after), 4)
monthly_pool = 1800.0
idle_pct = round(100.0 * cu_after / monthly_pool, 2)

def save_one(raw_path, out_name, sess_name, rc):
    txt = pathlib.Path(raw_path).read_text(errors="replace")
    if "===JSON_START===" not in txt or "===JSON_END===" not in txt:
        print(f"ERROR: JSON markers missing in {raw_path}; tail:\n{txt[-1200:]}")
        return False
    blob = txt.split("===JSON_START===")[1].split("===JSON_END===")[0].strip()
    data = json.loads(blob)
    gpu_name = data.get("environment", {}).get("gpu_name", "unknown")
    data["colab_telemetry"] = {
        "session_name": sess_name,
        "runtime": f"Colab Pro/Ultra GPU ({gpu_name})",
        "exit_code": rc,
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

ok1 = save_one("/tmp/sh_v30_out.txt", "strat_892b580800_shannon_c7_5_v30_colab_live.json", "shannon_v30_892b", rc_sh)
ok2 = save_one("/tmp/rm_v30_out.txt", "strat_892b580800_ramsey_r3_10_v30_colab_live.json", "ramsey_v30_892b", rc_rm)
print("EXTRACT_STATUS:", ok1, ok2)
PYEOF

echo "=== DONE_V30 $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="
