#!/bin/bash
# Re-tests the witnesses of the hyperedge template with two solvers, one process at a time.
#   PY=python3 (scipy, HiGHS)   PYCP=python3 (ortools, CP-SAT)   ./hiper_sina.sh
# With file arguments (./hiper_sina.sh tanik/x.g6 ...) only those files are tested and the logs are appended to.
# Logs: out/hiper_karsi_ornekler.log, out/hiper_highs.log, out/hiper_cpsat.log
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
PY=${PY:-python3}
PYCP=${PYCP:-python3}
cd "$(dirname "$0")" || exit 1
mkdir -p out
if [ $# -gt 0 ]; then FILES="$@"; APPEND=1; else
FILES=$(ls tanik/hiper_tam_*.g6 tanik/hiper_tam18*.g6 tanik/hiper_uc_*.g6 tanik/hiper_cift_*.g6; ls tanik/tablo_n*_e*.g6 | sort -t_ -k2.2 -n)
nice -n 19 $PY hiper_karsi.py < /dev/null > out/hiper_karsi_ornekler.log 2>&1
fi
[ -z "$APPEND" ] && : > out/hiper_highs.log
for f in $FILES; do
  t0=$(date +%s); echo "== $f" >> out/hiper_highs.log
  nice -n 19 timeout 900 $PY dort_duzenli.py < "$f" >> out/hiper_highs.log 2>&1
  rc=$?; [ $rc -eq 124 ] && echo "TIMEOUT (900 s)" >> out/hiper_highs.log
  echo "seconds=$(( $(date +%s) - t0 )) exit=$rc" >> out/hiper_highs.log
done
[ -z "$APPEND" ] && : > out/hiper_cpsat.log
for f in $FILES; do
  t0=$(date +%s); echo "== $f" >> out/hiper_cpsat.log
  nice -n 19 timeout 1000 $PYCP cpsat_tek.py 900 < "$f" >> out/hiper_cpsat.log 2>&1
  rc=$?
  echo "seconds=$(( $(date +%s) - t0 )) exit=$rc" >> out/hiper_cpsat.log
done
echo FINISHED > out/hiper_sina.done
