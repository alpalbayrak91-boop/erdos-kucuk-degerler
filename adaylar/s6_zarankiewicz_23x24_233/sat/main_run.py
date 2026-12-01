#!/usr/bin/python3
"""usage: main_run.py TAG [time_limit_s]   (expects cnf/TAG.cnf; writes proofs/TAG.drat, logs/TAG.json)"""
import sys, json, os, time, subprocess
import run
B = run.BASE
tag = sys.argv[1]; tl = int(sys.argv[2]) if len(sys.argv) > 2 else 40000
cnf = f'{B}/cnf/{tag}.cnf'; proof = f'{B}/proofs/{tag}.drat'
rec = dict(tag=tag, cnf_sha256=run.sha(cnf), started=time.strftime('%F %T'))
hdr = open(cnf).readline().split(); rec['vars'] = int(hdr[2]); rec['clauses'] = int(hdr[3])
st, dt, model = run.solve(cnf, proof, tlim=tl)
rec.update(status=st, solve_wall=round(dt, 1))
if st == 'UNSATISFIABLE':
    rec['proof_bytes'] = os.path.getsize(proof)
    rec['proof_sha256'] = run.sha(proof)
    v, dtc, tailout = run.drat_check(cnf, proof, tlim=60000)
    rec.update(drat=v, drat_wall=round(dtc, 1), drat_tail=tailout)
elif st == 'SATISFIABLE':
    meta = json.load(open(f'{B}/cnf/{tag}.meta.json'))
    M = run.matrix_from_model(meta['X'], model)
    json.dump(M, open(f'{B}/models/{tag}.json', 'w'))
    rec['model'] = f'models/{tag}.json'
json.dump(rec, open(f'{B}/logs/{tag}.json', 'w'), indent=1)
print(json.dumps({k: v for k, v in rec.items() if k != 'drat_tail'}), flush=True)
