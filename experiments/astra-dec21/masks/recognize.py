"""Finite exact reduction graphs and saturated head routing tests.
Terms are zero-based de Bruijn indices, x is the free mask.
All reducts include internal reductions under lambdas. A budget exit is UNKNOWN.
"""
from functools import lru_cache
from collections import deque
from itertools import product
from math import factorial
X = 'x'

def lam(k,t):
    for _ in range(k):
        t=('L',t)
    return t

def app(f,*args):
    for a in args:
        f=('A',f,a)
    return f

def islam(t):
    return type(t) is tuple and t[0]=='L'

def isapp(t):
    return type(t) is tuple and t[0]=='A'

def shift(t,inc,depth=0):
    if isapp(t):
        return app(shift(t[1],inc,depth),shift(t[2],inc,depth))
    if islam(t):
        return lam(1,shift(t[1],inc,depth+1))
    return t+inc if t!=X and t>=depth else t

def plug(t,v,depth=0):
    if isapp(t):
        return app(plug(t[1],v,depth),plug(t[2],v,depth))
    if islam(t):
        return lam(1,plug(t[1],v,depth+1))
    if t==X or t<depth:
        return t
    if t==depth:
        return shift(v,depth)
    return t-1

def steps(t):
    if isapp(t):
        if islam(t[1]):
            yield plug(t[1][1],t[2])
        for a in steps(t[1]):
            yield app(a,t[2])
        for b in steps(t[2]):
            yield app(t[1],b)
    if islam(t):
        for a in steps(t[1]):
            yield lam(1,a)

def head(t):
    while isapp(t):
        t=t[1]
    return t

def hasx(t):
    if isapp(t):
        return hasx(t[1]) or hasx(t[2])
    if islam(t):
        return hasx(t[1])
    return t==X

def closed(t,depth=0):
    if isapp(t):
        return closed(t[1],depth) and closed(t[2],depth)
    if islam(t):
        return closed(t[1],depth+1)
    return t!=X and t<depth

def visit(t,p=()):
    yield p,t
    if isapp(t) or islam(t):
        yield from visit(t[1],p+(1,))
    if isapp(t):
        yield from visit(t[2],p+(2,))

def replace(t,p,val=X):
    if not p:
        return val
    a=t[p[0]]
    return t[:p[0]]+(replace(a,p[1:],val),)+t[p[0]+1:]

def masks(t):   # all antichains of sites, including the empty one
    yield X
    if isapp(t):
        for a in masks(t[1]):
            for b in masks(t[2]):
                yield app(a,b)
    elif islam(t):
        for a in masks(t[1]):
            yield lam(1,a)
    else:
        yield t

def graph(t,limit=50000):
    seen={t}
    q=deque([t])
    while q:
        u=q.popleft()
        for v in steps(u):
            if v not in seen:
                if len(seen)>=limit:
                    raise RuntimeError("UNKNOWN: graph exceeds cap")
                seen.add(v)
                q.append(v)
    return seen

def good(t,limit=50000):
    seen={t}
    q=deque([t])
    while q:
        u=q.popleft()
        if not hasx(u) or head(u)==X:
            return True
        for v in steps(u):
            if v not in seen:
                if len(seen)>=limit:
                    raise RuntimeError("UNKNOWN: mask graph exceeds cap")
                seen.add(v)
                q.append(v)
    return False

def forcing(t,leaf=True,closed_only=False):
    for p,s in visit(t):
        if leaf and type(s) is tuple:
            continue
        if closed_only and not closed(s):
            continue
        if not good(replace(t,p)):
            return False
    return True

def sf_finite(t):
    assert closed(t)
    return all(forcing(u) for u in graph(t))

def router(f):
    k=len(f)-1
    assert k>0 and all(1<=i<=k for i in f)
    return lam(k,app(*(k-i for i in f)))

def sat(fs):
    return app(*(router(f) for f in fs))

def mk(k):
    f=(k,k,*range(1,k))
    return sat([f]*(k+1))

def orbit(f):
    seen=set()
    i=0
    while i not in seen:
        seen.add(i)
        i=f[i]
    return seen

def step_vector(vec):
    if vec[0]==X:
        return None
    return tuple(vec[i] if i!=X else X for i in vec[0])

def cyclic(v):
    seen=set()
    while v not in seen:
        seen.add(v)
        v=step_vector(v)
    return v

def probe(v,i,j):
    q=v[i][:j]+(X,)+v[i][j+1:]
    v=v[:i]+(q,)+v[i+1:]
    seen=set()
    while v not in seen:
        seen.add(v)
        if v[0]==X:
            return 'HEAD',len(seen)-1
        if X not in v and q not in v:
            return 'ERASE',len(seen)-1
        v=step_vector(v)
    return 'BAD',len(seen)

def sf_router(fs):
    v=cyclic(fs)
    return all(probe(v,i,j)[0]!='BAD' for i in range(len(v)) for j in range(len(v)))

def test():
    # Bound variable under a binder, substitution across an interior binder.
    assert plug(lam(1,app(1,0)),0)==lam(1,app(1,0))
    assert plug(lam(1,app(2,1)),X)==lam(1,app(1,X))
    I=lam(1,0)
    B=lam(1,app(0,0,0))
    P=lam(1,B)
    M=app(P,P,P)
    N=app(lam(1,app(0,I,I,app(0,0,0))),P)
    assert graph(M)=={M,app(B,P)}
    assert all(forcing(u,leaf=False,closed_only=True) for u in graph(M))
    assert not sf_finite(M)
    assert forcing(N,leaf=False) and not sf_finite(N) and M in graph(N)
    Q=lam(2,app(0,X,0))
    QQ=app(P,P,Q)
    assert not good(QQ)
    F=lam(1,app(P,P,lam(2,app(0,app(2,0),0))))
    KI=lam(1,I)
    assert M in graph(app(F,I))
    assert graph(app(F,KI)).isdisjoint(graph(app(F,I)))
    print('Closed-site restriction refuted, initial-spelling restriction refuted, two actual closed outputs separated')
    print('full sizes',len(graph(M)),len(graph(N)),len(graph(QQ)),len(graph(app(F,I))),len(graph(app(F,KI))))
    for k in range(1,6):
        f=(k,k,*range(1,k))
        fs=(f,)*(k+1)
        m=mk(k)
        assert len(graph(m))==k
        assert sf_finite(m)
        counts=[probe(fs,i,j) for i in range(k+1) for j in range(k+1)]
        assert all(r=='HEAD' for r,_ in counts)
        rounds=max(n for _,n in counts)
        assert rounds==2*k+1
        print('M',k,'full graph',k,'leaf probes at root',len(counts),'worst blocks',rounds)
    # Independent exhaustive all-disjoint-bare-masks checks for both k<=2
    # rotations and the open position example. Not needed for proof.
    for name,m in [('Omega',mk(1)),('M2',mk(2)),('passive',M)]:
        total=bad=0
        for u in masks(m):
            total+=1
            if not good(u):
                bad+=1
        print(name,'all bare masks including unchanged',total,'bad',bad)
        assert (bad==0)==forcing(m)
    for k in range(1,6):
        total=positive=0
        for f in product(range(1,k+1),repeat=k+1):
            total+=1
            ok=len(orbit(f))==k+1
            assert ok==sf_router((f,)*(k+1))
            if k<=3 and f[0]==k:
                assert sf_finite(sat([f]*(k+1)))==ok
            positive+=int(ok)
        assert positive==k*factorial(k)
        print('routing',k,'all words',total,'positive',positive)
    # Mixed last-argument-head words. Every full beta step is then a head
    # step in each reachable block. Test against the general vector procedure.
    k=2
    words=tuple((k,)+t for t in product(range(1,k+1),repeat=k))
    pos=total=0
    for fs in product(words,repeat=k+1):
        a,b=sf_finite(sat(fs)),sf_router(fs)
        assert a==b
        total+=1
        pos+=int(a)
    print('mixed routing k=2 last head',total,'positive',pos)
if __name__=='__main__':
    test()
