"""Direct de Bruijn controls for matching call colours. Python 3, no dependencies.

Every operator node and binder carries its original address. Variables carry
an index. A repeated address after reduction means a copy, not a new vertex.
The second reducer works with ordinary unmarked terms and index shifting.
"""
from functools import reduce

def app(x,y): return ("@",x,y)
def lam(x): return ("L",x)
I=lam(0)
H=lam(app(app(0,0),0))
X=app(H,H)
G=lam(app(0,H))
O=lam(app(0,0))
omega=app(O,O)
const=lam(H)

# Tuples below use a node label in position 0. No open source terms.
def paint(m,p):
    if type(m)==int:return m
    return (p,)+tuple(paint(b,p+str(i)) for i,b in enumerate(m[1:]))
def bare(m):
    if type(m)==int:return m
    return ("L" if len(m)==2 else "@",)+tuple(bare(a) for a in m[1:])
def vertices(m):
    if type(m)!=int:
        yield m[0]
        for a in m[1:]:yield from vertices(a)
def subst(m,n,k=0):
    # All actual redex arguments used here are closed.
    if type(m)==int:return n if m==k else m-(m>k)
    return (m[0],)+tuple(subst(a,n,k+(len(m)==2)) for a in m[1:])
def checkclosed(m,k=0):
    if type(m)==int:assert 0<=m<k
    else:
        for a in m[1:]:checkclosed(a,k+(len(m)==2))
def contractions(m,addr=()):
    if type(m)!=int:
        if len(m)==3 and type(m[1])!=int and len(m[1])==2:
            yield addr
        for i,b in enumerate(m[1:],1): yield from contractions(b,addr+(i,))
def step(m,addr,pairs):
    if not addr:
        pairs.append((m[0],m[1][0]))
        checkclosed(m[2])
        return subst(m[1][1],m[2])
    i=addr[0]
    return m[:i]+(step(m[i],addr[1:],pairs),)+m[i+1:]
def match(x,y,pairs):
    assert bare(x)==bare(y)
    if type(x)!=int:
        pairs.append((x[0],y[0]))
        for a,b in zip(x[1:],y[1:]): match(a,b,pairs)
def classes(x,f,pairs):
    graph={p:{p} for p in list(vertices(x))+list(vertices(f))+["Froot"]}
    for a,b in pairs:
        both=graph[a]|graph[b]
        for j in both:graph[j]=both
    active={tuple(sorted(graph[a])) for a in vertices(x) if all(b.startswith("x") for b in graph[a])}
    return tuple(sorted(active))
def tag(i):return lam(reduce(lambda a,_:app(0,a),range(i),0))
def alter(x,red,i,k=()):
    if type(x)==int:return k[x]
    if len(x)==2:
        body=alter(x[1],red,i,(0,)+tuple(a+1+(x[0] in red) for a in k))
        return lam(lam(body)) if x[0] in red else lam(body)
    t=alter(x[1],red,i,k)
    return app(app(t,tag(i)) if x[0] in red else t,alter(x[2],red,i,k))

# Independent reducer for unmarked expressions with no retained origin data.
def raiseFree(t,d,k=0):
    if type(t)==int:return t+(d if t>=k else 0)
    if t[0]=="L":return lam(raiseFree(t[1],d,k+1))
    return app(raiseFree(t[1],d,k),raiseFree(t[2],d,k))
def replace(t,n,k=0):
    if type(t)==int:
        if t==k:return raiseFree(n,k)
        return t if t<k else t-1
    if t[0]=="L":return lam(replace(t[1],n,k+1))
    return app(replace(t[1],n,k),replace(t[2],n,k))
def fire(t):assert t[0]=="@" and t[1][0]=="L";return replace(t[1][1],t[2])

def two(t):return fire(app(fire(t[1]),t[2]))

def locked(n,k):
    # n unfoldings left. k of the n-1 right unfoldings precede the F step.
    x=paint(X,"x");g=paint(G,"g");a=x;b=("Froot",g,x);pairs=[]
    for _ in range(n):
        pos,=contractions(a)
        a=step(a,pos,pairs)
    for _ in range(k):
        q,=contractions(b[2])
        b=step(b,(2,)+q,pairs)
    b=step(b,(),pairs)
    for _ in range(n-1-k):
        q,=contractions(b)
        b=step(b,q,pairs)
    match(a,b,pairs)
    groups=classes(x,g,pairs)
    assert groups==(() if n==1 else (("x","x0"),))
    for group in groups:
        for i in [0,1,2,7]:
            t=alter(x,group,i)
            assert t!=X and two(t)==app(X,H)
    return groups

def controls():
    # A globally forced join with live input, and one with erasure.
    print("live n=1",locked(1,0),"n=2",locked(2,0))
    c=paint(const,"f");h=paint(H,"x");ps=[]
    match(h,step(("Froot",c,h),(),ps),ps)
    assert not classes(h,c,ps)
    # A canonical join where no supplementary label can change the result.
    # All instances reduce to H because the operator is constant.
    z=lam(app(const,app(0,0)))
    b=paint(app(z,z),"x");ps=[];fc=paint(const,"f")
    match(step(b,(),ps),("Froot",fc,b),ps)
    free,=classes(b,fc,ps)
    assert set(free)=={"x","x0","x1","x001","x101"}
    for i in range(12):
        t=alter(b,free,i)
        assert two(t)==app(const,t)
        assert fire(two(t))==H
    print("erasing n=0 forced, canonical free",free,"tags 0..11 collapse")
    # Positive check: changing one branch without transferring the matching
    # binders is not in general a simulation.
    assert fire(app(lam(lam(0)),I))==I
    assert fire(app(lam(lam(1)),I))!=I
    total=0
    for n in range(1,17):
        for k in range(n):
            locked(n,k);total+=1
    print("live paths",total,"all forced or purely administrative")

if __name__=="__main__": controls()
