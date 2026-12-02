#!/usr/bin/env bash
# Reproduce the checks of this package. Run from anywhere:  bash reproduce.sh
#   1. compile the C/C++ tools
#   2. verify the five designs (F6_8514, S31_8596, F6_8530, F6_8538, S31_8604) with both verifiers (see README)
#   3. re-run the gadget census for cubic graphs on 10..18 vertices and diff it against logs/
#   4. re-run the f(5) optimum on the Tutte-Coxeter graph (CP-SAT, 300 s limit)
# Environment: PY=<python3 with networkx and ortools> (auto-detected), OMP_NUM_THREADS (default 2),
#              F5_TIME (seconds for step 4, default 300), NICE (default "nice -n 10").
set -u
cd "$(dirname "$0")"
PKG=$(pwd)
mkdir -p work src/bin
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}
NICE=${NICE-nice -n 10}
F5_TIME=${F5_TIME:-300}

if [ -z "${PY:-}" ]; then
  for c in python3 /usr/bin/python3; do
    if "$c" -c 'import networkx, ortools' 2>/dev/null; then PY=$c; break; fi
  done
fi
if [ -z "${PY:-}" ]; then echo "need a python3 with networkx and ortools (pip install networkx ortools)"; exit 2; fi
echo "python: $PY ($($PY --version 2>&1)); threads: $OMP_NUM_THREADS; $(date -u +%FT%TZ)"

declare -a NAMES RESULTS NOTES
record() { NAMES+=("$1"); RESULTS+=("$2"); NOTES+=("$3"); }

# ---------------------------------------------------------------- 1. compile
echo; echo "== 1. compile C/C++ tools"
ok=1
{ $NICE gcc  -O2 -o src/bin/cyc src/cyc.c &&
  $NICE gcc  -O2 -o src/bin/gadget_scan src/gadget_scan.c &&
  $NICE gcc  -O2 -o src/bin/anneal2 src/anneal2.c -lm &&
  $NICE g++ -O2 -std=c++20 -fopenmp -o src/bin/enumcyc src/referee/enumcyc.cpp &&
  $NICE g++ -O2 -std=c++20 -fopenmp -o src/bin/cyc_mitm src/referee/cyc_mitm.cpp; } > work/compile.log 2>&1 || ok=0
tail -3 work/compile.log
[ $ok = 1 ] && record "1 compile" PASS "cyc gadget_scan anneal2 enumcyc cyc_mitm" || record "1 compile" FAIL "see work/compile.log"

# ---------------------------------------------------------------- 2. verify designs
echo; echo "== 2. verify both designs with both verifiers"
for lab in F6_8514 S31_8596 F6_8530 F6_8538 S31_8604; do
  echo "-- $lab"
  $NICE $PY src/verify_design.py designs/$lab.json --work work > work/verify_$lab.log 2>&1
  rc=$?
  grep -E "expanded order|identical to shipped|^SUMMARY|direct counts|triangles|window verification time|VERDICT|Traceback|Error" work/verify_$lab.log
  if [ $rc = 0 ] && grep -q "VERDICT $lab PASS" work/verify_$lab.log; then
    record "2 verify $lab" PASS "block decomposition + direct count"
  else
    record "2 verify $lab" FAIL "see work/verify_$lab.log"
  fi
done

# ---------------------------------------------------------------- 3. gadget census
echo; echo "== 3. gadget census, cubic graphs on 10..18 vertices"
census_ok=1
for m in 10 12 14 16 18; do
  # squarefree connected cubic graphs, attachment distance >= 3 (logs/gad_<m>.*)
  $NICE nauty-geng -q -c -d3 -D3 -f $m 2>/dev/null | $NICE src/bin/gadget_scan 3 > work/gad_$m.txt 2> work/gad_$m.err
  # all connected cubic graphs, no distance condition (logs/gad2_<m>.*)
  $NICE nauty-geng -q -c -d3 -D3 $m 2>/dev/null | $NICE src/bin/gadget_scan 2 > work/gad2_$m.txt 2> work/gad2_$m.err
  for t in gad gad2; do
    if cmp -s work/${t}_$m.txt logs/${t}_$m.txt && cmp -s work/${t}_$m.err logs/${t}_$m.err; then s=identical-to-logs; else s=DIFFERS; census_ok=0; fi
    echo "G on $m vertices [$t]: $(cat work/${t}_$m.err)  ($s)"
  done
done
[ $census_ok = 1 ] && record "3 gadget census 10..18" PASS "counts and hits identical to logs/" || record "3 gadget census 10..18" FAIL "differs from logs/"

# ---------------------------------------------------------------- 4. f(5) on Tutte-Coxeter
echo; echo "== 4. f(5) optimum on the Tutte-Coxeter graph, library {H7,H15}, time limit ${F5_TIME}s"
$NICE $PY src/egopt.py bases/base_tutte_coxeter.g6 --k 5 --lib H7,H15 --time "$F5_TIME" > work/f5_tc.log 2>&1
cat work/f5_tc.log
if grep -q -- "-> OPTIMAL order=370" work/f5_tc.log; then
  record "4 f(5) Tutte-Coxeter" PASS "OPTIMAL, order 370"
elif grep -q "order=370" work/f5_tc.log; then
  record "4 f(5) Tutte-Coxeter" PARTIAL "order 370 found, optimality not proved within ${F5_TIME}s"
else
  record "4 f(5) Tutte-Coxeter" FAIL "see work/f5_tc.log"
fi

# ---------------------------------------------------------------- table
echo; echo "================ SUMMARY ================"
printf '%-28s %-8s %s\n' STEP RESULT NOTE
for i in "${!NAMES[@]}"; do printf '%-28s %-8s %s\n' "${NAMES[$i]}" "${RESULTS[$i]}" "${NOTES[$i]}"; done
fail=0; for r in "${RESULTS[@]}"; do [ "$r" = PASS ] || fail=1; done
exit $fail
