"""Finite script control, Python 3.12. Capture-free de Bruijn syntax,
fresh strings for open arguments. No library reducer or normalization oracle.
"""
assert __debug__
def app(f,*args):
    for x in args:
        f=(f,x)
    return f
def walk(x,act,d=0):
    if not isinstance(x,tuple): return act(x,d)
    return tuple(walk(y,act,d+(len(x)==1)) for y in x)
def subst(x,/,**values):
    # All replacements are locally closed, possibly with fresh free names.
    return walk(x,lambda y,d:values.get(y,y))
def fn(*args):
    b=args[-1]
    for k in reversed(args[:-1]):
        b=(walk(b,lambda y,d:d if y==k else y),)
    return b
def supply(f,z):
    def go(x,d):
        if not isinstance(x,int) or x<d: return x
        if x>d: return x-1
        # The operand at a weak head has no escaping de Bruijn indices.
        return z
    return walk(f[0],go)
def spine(y):
    xs=[]
    while isinstance(y,tuple) and len(y)==2:
        xs.append(y[1])
        y=y[0]
    return y,xs[::-1]
I=fn("x","x")
K=fn("x","y","x")
K2=fn("x","y","y")
W=fn("x",app("x","x"))
omega=app(W,W)
def choose(j,i):
    return K if j==i else K2
def pi(i):
    return fn("p",app("p",*([K2]*i),K))
def pair(x,y):
    return fn("h",app("h",x,y))
def mk(i,m,bad):
    assert i<m
    # The first command is needed at the last possible pair.
    # A hostile selector additionally calls n, as does each of
    # its choices. Dead arguments mention p,x,h and diverge.
    s=pi(i)
    if bad:
        inert=app(omega,"p","x","h")
        cs=[app("n",choose(j,i),inert) for j in range(i+1)]
        s=fn("p",app("n",app("p",*cs),app(omega,"h","x")))
    end=I
    for j in reversed(range(i+1,m)): end=pair(app("x",pi(j)),end)
    payload=app("x",s)
    if bad: payload=app("n",payload,app(omega,"h"))
    out=app("n",pair(payload,end),I)
    for j in reversed(range(i)): out=pair(app("x",pi(j)),out)
    return fn("n","x",out)
def step(t):
    f,xs=spine(t)
    if f=="n": return "n",len(xs),app(K,*xs)
    if isinstance(f,tuple) and xs:
        return "b",len(xs),app(supply(f,xs[0]),*xs[1:])
    raise RuntimeError("no instruction")
def head(t,y):
    a=[]
    for _ in range(500):
        f,xs=spine(t)
        if f==y: return a,xs
        k,l,t=step(t)
        a.append((k,l))
    raise RuntimeError("stuck")
def test(i,m,bad):
    r=mk(i,m,bad)
    rx=app(r,"n","x")
    hs=["h"+str(j) for j in range(i+1)]
    tail=rx
    for j,h in enumerate(hs):
        moves,(left,tail)=head(app(tail,h),h)
        assert any(k=="n" for k,_ in moves)==(j==i)
    _,(sel,)=head(left,"x")
    old={"x":"w",**{h:"z"+str(j) for j,h in enumerate(hs)}}
    prior=subst(sel,**old)
    _,cs=head(app(prior,"p"),"p")
    assert len(cs)==i+1
    for j,c in enumerate(cs):
        _,rest=head(app(c,"aa","gg"),"aa" if j==i else "gg")
        assert not rest
    want=subst(sel,**{h:subst(c,p=rx) for h,c in zip(hs,cs)})
    source=app(prior,rx)
    script,(found,)=head(source,"x")
    assert found==want
    commands=[a for k,a in script if k=="n"]
    assert commands and min(commands)>0
    assert (not bad) or subst(found,n=K)!=found
    # Fix the unfilled x at arbitrary different closed terms. Stop at
    # the exact scripted application even when the new head can reduce.
    for x,w,z in [(I,K,omega),(omega,omega,K2),(K2,W,K)]:
        sigma={"x":x,"w":w,**{old[h]:z for h in hs}}
        t=subst(source,**sigma)
        for k,l in script:
            k1,l1,t=step(t)
            assert (k,l)==(k1,l1)
        assert t==app(x,subst(want,**sigma))
    print("short",i,"long",m,"hostile",bad,"beta",len(script)-len(commands),"demand arities",commands)
for i,m in [(0,1),(0,3),(1,2),(2,5),(5,6)]:
    for bad in [False,True]: test(i,m,bad)
