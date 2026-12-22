"""Finite models for projected identities only. No lambda reduction or syntax in this test."""
from itertools import product
from collections import Counter, defaultdict
U = (-1,0)
stats = Counter()

def iterate(f, x, n):
    for _ in range(n):
        x = f[x]
    return x

def components(vertices, edges):
    near = {v:set() for v in vertices}
    for v,w in edges:
        if v in vertices and w in vertices:
            near[v].add(w)
            near[w].add(v)
    label = {}
    for v in vertices:
        if v in label: continue
        todo = [v]
        while todo:
            u = todo.pop()
            if u in label: continue
            label[u]=v
            todo.extend(near[u])
    return label

def model(assignment):
    n=len(assignment)
    H=[2*j+2 for j in range(n)]
    def reduced(j,k):
        # Formal relation F^(h_j+1) W_j -> F^h_j x_j. Each use shortens k.
        while j>=0 and k>H[j]:
            k-=1
            j=assignment[j]
        return U if j<0 else (j,k)
    base={U:U}
    for j in range(n):
        for p in range(H[j]+1):
            base[j,p]=reduced(j,p+1)
    cycles=set()
    for x in base:
        y=iterate(base,x,len(base))
        cycle=frozenset(iterate(base,y,r) for r in range(len(base)))
        if y != U: cycles.add(cycle)
    other=[c for c in cycles if len(c)>1]
    mandatory={u for c in cycles if len(c)==1 for u in c}
    stats["schedules"]+=1
    for flags in product([0,1],repeat=len(other)):
        dead=mandatory.union(*(c for c,v in zip(other,flags) if v))
        def red(u): return U if u in dead else u
        F={red(u):red(v) for u,v in base.items()}
        assert all(F[red(u)]==red(v) for u,v in base.items())
        assert {v for v in F if F[v]==v}=={U}
        A=[iterate(F,(assignment[j],0),H[j]-1) for j in range(n)]
        B=[iterate(F,(j,0),H[j]) for j in range(n)]
        edges=list(zip(B,A))
        label=components(set(F),edges)
        fibres=defaultdict(set)
        for u,v in F.items(): fibres[v].add(label[u])
        assert all(F[a]==F[b] for a,b in edges)
        assert all(len(s)==1 for s in fibres.values())
        stats["models"]+=1
        b={j:next((s for s in range(len(F)+1) if iterate(F,(j,0),s)==U),None)
           for j in range(n)}
        collapsed={j for j in range(n) if B[j]==U}
        early={j for j in collapsed if b[j]<H[j]}
        outside={x for x in F if x!=U}
        cut=components(outside,edges)
        t={i:(i,b[i]-1) for i in collapsed}
        sinks={v for v in outside if F[v]==U and v not in B}
        assert set(t.values())==sinks
        exits={i:[j for j in collapsed if A[j]!=U and cut[A[j]]==cut[t[i]]]
               for i in collapsed}
        assert all(len(v)==1 for v in exits.values())
        assert {v[0] for v in exits.values()}==collapsed
        if early: stats["early_hit_models"]+=1
        if any(exits[i][0]!=i for i in exits): stats["nonidentity_models"]+=1
        for C in range(1,2*n+4):
            if any(H[j]<C and b[j]==C for j in range(n)): continue
            short={i for i in collapsed if b[i]<C}
            paid={i for i in collapsed if H[i]<C}
            assert short==paid=={exits[i][0] for i in short}
            # For each low predecessor the barrier also prohibits a long path
            # from an arbitrary vertex, including one entering a terminal.
            far={iterate(F,x,C-1) for x in F}
            for j in range(n):
                if b[j] and b[j]<=H[j]+1 and b[j]<C:
                    assert (j,b[j]-1) not in far
                    stats["barrier_instances"]+=1
            stats["gaps"]+=1
        if assignment==(1,0):
            print("two-row", "killed" if dead else "intact", "A",A,"B",B,
                  "first_hit",b,"exits",exits,"early",sorted(early))
for n in range(1,5):
    for assignment in product(range(-1,n),repeat=n):
        model(assignment)
print(dict(sorted(stats.items())))
