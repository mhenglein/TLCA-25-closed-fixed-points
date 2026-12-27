"""Finite falsification tests only. Negative integers are free variables."""
from functools import reduce
from itertools import product
def app(*ts): return reduce(lambda f,x: (f,x),ts)
def lam(n,t):
    for _ in range(n): t=(t,)
    return t
def subst(t,f,d=0):
    if type(t)==int: return t if t<d else f(t-d,d)
    return tuple(subst(x,f,d+(len(t)==1)) for x in t)
def beta(b,v):
    return subst(b,lambda i,d: subst(v,lambda k,h:k+h+d) if i==0 else i+d-1)
def islam(t): return type(t)==tuple and len(t)==1
def isapp(t): return type(t)==tuple and len(t)==2
def steps(t):
    if type(t)==int:return
    if isapp(t) and islam(t[0]): yield beta(t[0][0],t[1])
    for j,u in enumerate(t):
        for r in steps(u): yield t[:j]+(r,)+t[j+1:]
def head(t):
    assert isapp(t)
    a,b=t
    if islam(a): return beta(a[0],b),True
    return (head(a)[0],b),False
def nf(t):
    for _ in range(90):
        v=next(steps(t),None)
        if v is None:return t
        t=v
    raise AssertionError("normalization budget")
def clock(m):
    e=lam(m+1,app(m,m,*range(m-1,-1,-1)))
    return app(e,e,*([lam(1,0)]*(m-1)),lam(1,app(0,-1,-2)))
def readings(m):
    t=clock(m)
    seen={t}; layer={t}
    for _ in range(9):
        layer={v for u in layer for v in steps(u)}-seen
        seen.update(layer)
    strings=set()
    for u in seen:
        root=[]
        for i in range(60):
            u,b=head(u)
            if b: root.append(i)
        assert len(root)>=10
        assert all(q-p==m+1 for p,q in zip(root[-10:],root[-9:]))
        strings.add(tuple(root))
    print("arity",m,"reducts",len(seen),"60-step traces",len(strings))
    return strings
assert readings(1).isdisjoint(readings(2))
# Decode a single open witness H(v,t) with t a tuple of arguments,
# and read two independent rows by packs with differing arities.
# Test the open equality D U = R with a free head H to expose errors.
for a,b in product(range(5),repeat=2):
    for i,k in enumerate([a,b]):
        args=list(range(k-1,-1,-1))
        tag=lam(2,1-i)
        # use fixed-width outer package (tag, tuple), even when k=0
        data=lam(1,app(0,*[j+1 for j in args]))
        packet=lam(1,app(0,tag,subst(data,lambda j,h:j+h+1)))
        # Form U, projecting all arguments from the inner tuple.
        alts=[app(-3-r,-1,-2,*[app(0,lam(2,0),lam(c,c-j-1)) for j in range(c)])
              for r,c in enumerate([a,b])]
        U=lam(1,app(-5,app(0,lam(2,1),*alts)))
        assert nf(lam(k,app(U,packet)))==lam(k,app(-5,app(-3-i,-1,-2,*args)))
print("50 open component checks passed")
