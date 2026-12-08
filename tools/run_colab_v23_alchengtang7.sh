#!/usr/bin/env bash
set -u
EKD=/home/alp/workspace/agent-hub/projects/erdos-kucuk-degerler
SESS="colab_v23_alcheng"
LOG=/tmp/colab_v23_alcheng_master.log
exec > "$LOG" 2>&1
echo "=== START $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="
echo "=== CU BEFORE ==="
colab usage
echo "=== CREATING L4 GPU SESSION $SESS ==="
colab new -s "$SESS" --gpu L4
NEW_RC=$?
echo "NEW_RC=$NEW_RC"
if [ "$NEW_RC" -ne 0 ]; then
  echo "L4 unavailable, falling back to --high-mem CPU"
  colab new -s "$SESS" --high-mem
fi
echo "=== INSTALLING ORTOOLS ==="
colab install -s "$SESS" ortools
echo "=== RUNNING SHANNON C7^5 v23 (Z5 + 14-CLASS Z7) ==="
colab exec -s "$SESS" -f "$EKD/tools/colab_shannon_c7_5_v23_alchengtang7.py" --timeout 0
SH_RC=$?
echo "SH_RC=$SH_RC"
colab download -s "$SESS" shannon_v23_result.json "$EKD/data/verified_witnesses/strat_4aa0b76925_v23_shannon_c7_5_colab_live.json"
echo "=== RUNNING RAMSEY R(3,10;40) v23 (Z10 + Z8 CEGAR + 2-SWAP PT) ==="
colab exec -s "$SESS" -f "$EKD/tools/colab_ramsey_r3_10_v23_alchengtang7.py" --timeout 0
RM_RC=$?
echo "RM_RC=$RM_RC"
colab download -s "$SESS" ramsey_v23_result.json "$EKD/data/verified_witnesses/strat_4aa0b76925_v23_ramsey_r3_10_colab_live.json"
echo "=== STOPPING $SESS ==="
colab stop -s "$SESS"
echo "=== CU AFTER ==="
colab usage
echo "=== DONE_V23 $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="
