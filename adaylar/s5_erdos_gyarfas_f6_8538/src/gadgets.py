"""Gadget traversal-length sets for Garcia's H7 and H15 (independent recomputation)."""
from collections import defaultdict
def paths(adj, p, q):
    out=set(); vis={p}
    def dfs(u,d):
        for v in adj[u]:
            if v==q: out.add(d+1)
            elif v not in vis:
                vis.add(v); dfs(v,d+1); vis.discard(v)
    dfs(p,0); return sorted(out)
def cycles(adj):
    nodes=sorted(adj); idx={v:i for i,v in enumerate(nodes)}; out=defaultdict(int)
    for s in nodes:
        path=[s]; vis={s}
        def dfs(u):
            for v in adj[u]:
                if idx[v]<idx[s]: continue
                if v==s:
                    if len(path)>=3 and idx[path[1]]<idx[path[-1]]: out[len(path)]+=1
                elif v not in vis:
                    vis.add(v); path.append(v); dfs(v); path.pop(); vis.discard(v)
        dfs(s)
    return dict(sorted(out.items()))
def mk(E):
    adj=defaultdict(set)
    for a,b in E: adj[a].add(b); adj[b].add(a)
    return adj
H7E=[('v','a'),('a','b'),('b','w'),('c','v'),('w','d'),('a','c'),('c','u'),('u','d'),('d','b')]
H7=mk(H7E)
H15E=[(p+X,q+X) for X in 'AB' for p,q in H7E]+[('vA','vB'),('wA','z'),('z','wB')]
H15=mk(H15E)
if __name__=='__main__':
    print('H7 deg',{v:len(H7[v]) for v in H7})
    print('H7 cycles',cycles(H7))
    for p,q in [('u','v'),('u','w'),('v','w')]: print('H7',p,q,paths(H7,p,q))
    print('H15 n',len(H15),'deg2',[v for v in H15 if len(H15[v])==2])
    print('H15 cycles',cycles(H15))
    for p,q in [('z','uB'),('z','uA'),('uB','uA')]: print('H15',p,q,paths(H15,p,q))
