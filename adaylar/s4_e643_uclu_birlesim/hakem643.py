"""Hakem denetimi: g3(n) < T iddiasi, en dusuk dereceli kose yontemiyle, ajan kodundan bagimsiz.
F, {0..n-1} uzerinde T uclu, yasaksiz; 0 en dusuk dereceli kose, derecesi delta; T - g_onceki <= delta <= floor(3T/n).
0'in bag cizgesi L, {1..n-1} uzerinde delta kenarli; es yapi sinifi basina bir temsilci (nauty-geng).
Her L icin tanim modeli (her 6'li icin en cok bir bolunme), |F| = T, her kosenin derecesi >= delta. Hepsi olursuzsa g3(n) < T."""
import sys, itertools, subprocess, time
from ortools.sat.python import cp_model
def g6dec(s):
    n=ord(s[0])-63
    bits=[(ord(c)-63)>>(5-k)&1 for c in s[1:] for k in range(6)]
    pairs=[(i,j) for j in range(1,n) for i in range(j)]
    return [p for p,b in zip(pairs,bits) if b]
n=int(sys.argv[1]); T=int(sys.argv[2]); g_onceki=int(sys.argv[3]); sn=float(sys.argv[4])
TR=list(itertools.combinations(range(n),3)); idx={t:i for i,t in enumerate(TR)}
SIX=[]
for S in itertools.combinations(range(n),6):
    SIX.append([(idx[A],idx[tuple(v for v in S if v not in A)]) for A in itertools.combinations(S,3) if S[0] in A])
toplam=0; sonuc={}
for delta in range(max(0,T-g_onceki),(3*T)//n+1):
    out=subprocess.run(['nauty-geng','-q',str(n-1),f'{delta}:{delta}'],capture_output=True,text=True).stdout.split()
    t0=time.time(); say={'YOK':0,'VAR':0,'BILINMIYOR':0}
    for g in out:
        L={(a+1,b+1) for a,b in g6dec(g)}
        m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in TR]
        for t in TR:
            if t[0]==0: m.Add(x[idx[t]]==(1 if (t[1],t[2]) in L else 0))
        for bol in SIX:
            ys=[]
            for a,b in bol:
                y=m.NewBoolVar(''); m.AddBoolAnd([x[a],x[b]]).OnlyEnforceIf(y); m.AddBoolOr([x[a].Not(),x[b].Not()]).OnlyEnforceIf(y.Not()); ys.append(y)
            m.Add(sum(ys)<=1)
        m.Add(sum(x)==T)
        for v in range(1,n): m.Add(sum(x[idx[t]] for t in TR if v in t)>=delta)
        s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=sn; s.parameters.num_search_workers=1
        r=s.Solve(m)
        say[{cp_model.INFEASIBLE:'YOK',cp_model.OPTIMAL:'VAR',cp_model.FEASIBLE:'VAR'}.get(r,'BILINMIYOR')]+=1
    toplam+=len(out); sonuc[delta]=(len(out),say,round(time.time()-t0))
    print(f"n={n} T={T} delta={delta}: cizge={len(out)} {say} sure={round(time.time()-t0)}s",flush=True)
print("OZET n=%d T=%d toplam_cizge=%d hepsi_olursuz=%s"%(n,T,toplam,all(v[1]['VAR']==0 and v[1]['BILINMIYOR']==0 for v in sonuc.values())))

PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"
