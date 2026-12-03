import pickle, itertools, sys
sys.path.insert(0,'.')
from analiz import masks_to_sets
store=pickle.load(open("/tmp/e272raw/stat_store.pkl","rb"))
for N in (6,7,8,9,10):
    fl,sts=store[(N,"max")]
    print("N=%d"%N)
    for F,s in zip(fl,sts):
        z=s["best"]["z"]; sets=masks_to_sets(F,N)
        thr=[t for t in sets if z in t]; av=[t for t in sets if z not in t]
        full=[t for t in itertools.chain(itertools.combinations(range(1,N+1),2),itertools.combinations(range(1,N+1),3)) if z in t]
        miss=[t for t in full if t not in set(thr)]
        extra=[t for t in thr if len(t)>3]
        fmt=lambda L:" ".join("".join(map(str,t)) if N<10 else ",".join(map(str,t)) for t in L)
        print(f"  z={z} a_z={s['best']['a']} avoiders=[{fmt(av)}] missing-2/3-sets-through-z=[{fmt(miss)}] extra-bigger-through-z=[{fmt(extra)}]")
