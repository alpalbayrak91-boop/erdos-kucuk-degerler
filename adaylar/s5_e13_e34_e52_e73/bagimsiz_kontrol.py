import itertools, math
# Erdos 13 r=2 (b=c allowed, per upstream def)
def ftf(A,r=2):
    for a in A:
        big=[x for x in A if x>a]
        for bs in itertools.combinations_with_replacement(big,r):
            if sum(bs)%a==0: return False
    return True
def e13(N,r=2):
    best=0;cnt=0;tot=0
    U=range(1,N+1)
    for m in range(1<<N):
        A=[i+1 for i in range(N) if m>>i&1]
        if ftf(A,r):
            tot+=1
            if len(A)>best: best,cnt=len(A),1
            elif len(A)==best: cnt+=1
    return best,cnt,tot
r=[e13(N) for N in range(1,17)]
print("13 f",[x[0] for x in r]); print("13 C",[x[1] for x in r]); print("13 F",[x[2] for x in r])
r3=[e13(N,3) for N in range(1,17)]
print("13r3 f",[x[0] for x in r3]); print("13r3 C",[x[1] for x in r3])
# Erdos 34
def cs(p):
    s=set();n=len(p)
    for u in range(n):
        t=0
        for v in range(u,n):
            t+=p[v]; s.add(t)
    return len(s)
mn=[];mx=[];T=[];cmn=[];cmx=[]
for n in range(1,9):
    vals=[cs(p) for p in itertools.permutations(range(1,n+1))]
    a,b=min(vals),max(vals);mn.append(a);mx.append(b);T.append(sum(vals));cmn.append(vals.count(a));cmx.append(vals.count(b))
print("34 min",mn);print("34 max",mx);print("34 T",T);print("34 Cmin",cmn);print("34 Cmax",cmx)
# Erdos 52
ag=[];mg=[];eq=[];wit={}
for n in range(1,11):
    a=m=e=0
    for k in range(1,n+1):
        for A in itertools.combinations(range(1,n+1),k):
            s=len({x+y for x in A for y in A});p=len({x*y for x in A for y in A})
            if s>p: a+=1; wit.setdefault(n,[]).append(A)
            elif p>s: m+=1
            else: e+=1
    ag.append(a);mg.append(m);eq.append(e)
print("52 add>mul",ag);print("52 mul>add",mg);print("52 eq",eq);print("52 wit n<=8",{k:v for k,v in wit.items() if k<=8})
