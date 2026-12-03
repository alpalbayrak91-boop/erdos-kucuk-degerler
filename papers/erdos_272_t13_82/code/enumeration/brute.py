#!/usr/bin/env python3
# Brute force, NO clique bounds / colouring / star pruning / singleton exclusion: over ALL nonempty subsets of [N]
# (singletons and [N] included), enumerate every AP-intersecting family by plain include/exclude recursion
# (only pairwise compatibility is checked), keep the non-starred ones, and compare with the fast C++ output.
import sys, itertools, json
def isap_set(S):
    l=sorted(S)
    if not l: return False
    if len(l)<=2: return True
    d=l[1]-l[0]
    return all(l[i+1]-l[i]==d for i in range(len(l)-1))
def run(N):
    subs=[frozenset(i+1 for i in range(N) if m>>i&1) for m in range(1,1<<N)]
    n=len(subs)
    comp=[[False]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j: comp[i][j]=isap_set(subs[i]&subs[j])
    C2=N*(N-1)//2
    found={}  # size -> set of families (frozenset of indices)
    allns=set()  # all nonstarred families (any size) -- to derive maximal ones
    cnt=[0]
    def rec(i,cur):
        cnt[0]+=1
        if i==n:
            if cur:
                inter=frozenset.intersection(*[subs[k] for k in cur])
                if not inter: allns.add(frozenset(cur))
            return
        rec(i+1,cur)
        if all(comp[i][k] for k in cur):
            cur.append(i); rec(i+1,cur); cur.pop()
    rec(0,[])
    return subs,allns,cnt[0]
def tolist(subs,fam): return sorted(sorted(subs[k]) for k in fam)
if __name__=="__main__":
    N=int(sys.argv[1]); C2=N*(N-1)//2
    subs,allns,nodes=run(N)
    res={}
    bysize={}
    for f in allns: bysize.setdefault(len(f),[]).append(f)
    out={"N":N,"nodes":nodes,"num_nonstarred_families_all_sizes":len(allns),"max_size":max(bysize)}
    out["count_by_size_top3"]={s:len(bysize[s]) for s in sorted(bysize)[-3:]}
    # maximal: no subset (any, incl singletons) can be added
    idx={s:i for i,s in enumerate(subs)}
    maximal=[]
    allset=allns
    for f in allns:
        # extendable iff f+{k} is AP-intersecting for some k not in f; since f+{k} may be starred only if k adds... check directly pairwise
        ext=False
        for k in range(len(subs)):
            if k in f: continue
            if all(isap_set(subs[k]&subs[j]) for j in f): ext=True;break
        if not ext: maximal.append(f)
    out["num_maximal_nonstarred"]=len(maximal)
    json.dump({"max_families":[tolist(subs,f) for f in bysize[C2+1]],"below_families":[tolist(subs,f) for f in bysize.get(C2,[])],
               "maximal_families":[tolist(subs,f) for f in maximal],"summary":out},open(f"/tmp/brute_N{N}.json","w"))
    print(json.dumps(out))
