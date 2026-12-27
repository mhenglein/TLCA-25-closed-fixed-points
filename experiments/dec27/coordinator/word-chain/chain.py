"""C0 ordered labels, 2026-12-27. Set PYTHONPATH=$P/experiments/resolution.
Exact DAGs. No hash-only word test. Small finite list from payments.
"""
from functools import cache
from itertools import count
import payments as p
import padded_minimum as ref

assert __debug__
OLD, = [a for a,t in p.positions(p.attach(p.KEY,'o',p.P)) if t=='o']
ARG, END = '011', '1'
nodes=[]
interns={}
def word(parts):
    parts=tuple(parts)
    if parts not in interns:
        interns[parts]=len(nodes)
        nodes.append(parts)
    return interns[parts]
def join(x,y,z,tag):
    return word(nodes[x]+((tag,y),)+nodes[z])
@cache
def mass(w):
    return sum(1 if a[0]=='s' else mass(a[1]) for a in nodes[w])
def images(tab):
    @cache
    def phi(w):
        return word(v for tag,i in nodes[w] for v in (nodes[tab[i]] if tag=='s'
                                                       else ((tag,phi(i)),)))
    return phi
def number(x):
    labels=count()
    def f(t):
        return word((('s',next(labels)),)),tuple(map(f,t)) if isinstance(t,tuple) else t
    return f(x)
def table(t):
    yield t[0]
    if isinstance(t[1],tuple):
        for v in t[1]:
            yield from table(v)
def bare(t):
    return tuple(map(bare,t[1])) if isinstance(t[1],tuple) else t[1]
def at(t,path):
    for c in path:
        t=t[1][int(c)]
    return t
def put(t,path,u):
    if not path:
        return u
    w,sons=t
    i=int(path[0])
    return w,sons[:i]+(put(sons[i],path[1:],u),)+sons[i+1:]
def lift(t,n,d=0):
    if n==0:
        return t
    w,a=t
    if isinstance(a,tuple):
        return w,tuple(lift(u,n,d+(len(a)==1)) for u in a)
    return w,a+n if type(a)==int and a>=d else a
def subst(t,binder,value,d=0):
    w,a=t
    if isinstance(a,tuple):
        return w,tuple(subst(u,binder,value,d+(len(a)==1)) for u in a)
    if a==d:
        return join(w,binder,value[0],'A'),lift(value,d)[1]
    return w,a-1 if type(a)==int and a>d else a
def closed(t,d=0):
    a=t[1]
    if isinstance(a,tuple):
        return all(closed(u,d+(len(a)==1)) for u in a)
    return type(a)==int and a<d
def step(t,path):
    w,((b,(body,)),value)=at(t,path)
    j,u=subst(body,b,value)
    return put(t,path,(join(w,b,j,'R'),u)),b
def advance(t,rr):
    out={}
    for path in sorted(rr,key=lambda s:(len(s),s),reverse=True):
        t,out[path]=step(t,path)
    return t,tuple(out[k] for k in sorted(rr))
def opening():
    x=p.P
    for _ in range(2):
        r=p.head(x)
        yield {r}
        x=p.contract(x,r)
    assert x==p.Y
    for rr in list(p.path(p.Y,p.B,p.D,p.P))[:6]:
        yield rr
        x=p.round_at(x,rr)
    for _ in range(2):
        r=p.head(x)
        yield {r}
        x=p.contract(x,r)
    assert x==p.field(0,p.P)
ops=list(opening())
assert len(ops)==10
def unfold(t):
    assert bare(t)==p.P
    allw=[]
    for rr in ops:
        t,r=advance(t,rr)
        allw+=r
    assert bare(t)==p.field(0,p.P)
    return t,tuple(allw)
def replace(t,pref,us):
    return put(t,pref,us)
def H(n,t):
    for _ in range(n):
        t=p.field(0,t)
    return t
def seqhead(t,pref,n,verify=False):
    for _ in range(n):
        s=at(t,pref)
        a=p.head(bare(s))
        u,_=step(s,a)
        if verify:
            assert bare(u)==p.contract(bare(s),a)
        t=put(t,pref,u)
    return t
def run(m,limit):
    c=p.OMEGA
    Z=p.bind("z d",p.app("z","z",H(m,"d")))
    C=lambda d:p.app(Z,Z,d)
    R=p.bind("r d a",p.attach(c,p.app("r","r","d","a"),"a"))
    Y=lambda d,a:p.app(R,R,d,a)
    F=lambda t:p.attach(c,t,p.P)
    u=lambda k:Y(C(H(m*k,p.P)),p.P)
    X=(p.bind("h",Y(C("h"),"h")),p.P)
    x=number(X)
    assert closed(x)
    y=seqhead(x,"",1,True)
    assert bare(y)==u(0)
    # First B enters U. Later B moves the same Z twice.
    def right(y):
        return seqhead(y,ARG[:-1],2,True)
    # Do the additional inner openings before R. R commutes with them.
    def left(y,k):
        bills=[]
        for z in range(m*k,m*(k+1)):
            path=ARG+OLD*z
            field,paid=unfold(at(y,path))
            bills.append(paid)
            y=put(y,path,field)
        return seqhead(y,"",3,k<2),tuple(bills)
    assert at(y,ARG)[1]==at(y,END)[1]
    assert at(y,ARG)[0]!=at(y,END)[0]
    a0,w0=left(y,0)
    U=right(y)
    assert bare(U)==u(1) and bare(a0)==F(u(1))
    # Independent complete unlabelled trial, including the old path on right.
    sr=X
    sr=p.contract(sr,"")
    for j in range(m):
        for rr in ops:
            sr=p.round_at(sr,{ARG+OLD*j+v for v in rr})
    for j in range(3):sr=p.contract(sr,p.head(sr))
    tr=F(X)
    tr=p.contract(tr,OLD)
    for j in range(2):
        pr=OLD+ARG[:-1]
        tr=p.contract(tr,pr+p.head(p.at(tr,pr)))
    assert sr==tr==bare(a0)
    alpha=at(a0,OLD)
    assert at(alpha,END)[1]==at(y,END)[1]
    assert at(alpha,ARG+OLD*m)!=at(U,ARG+OLD*m)
    # Reset *all* nodes at U, including lambdas, variables and application roots.
    fresh=number(u(1))
    A,B=images(tuple(table(alpha))),images(tuple(table(U)))
    selected=w0
    z=at(a0,'1')   # distinct terminal of the actual endpoint
    def vis(z,paid):
        for row in paid:
            r,w=unfold(z)
            assert w==row
            z=at(r,OLD)
        return z
    z=vis(z,w0)
    assert z==at(alpha,ARG+OLD*m)
    reference=mass(w0[-1][0])
    print("m",m,"nodes",len(list(table(x))),"prices",4+10*m,3,
          "paid/group",sum(map(len,w0)),"first",reference)
    for k in range(1,limit+1):
        up,actual=left(alpha,k)
        wnext,wk=left(fresh,k)
        assert tuple(tuple(A(i) for i in row) for row in wk)==actual
        assert tuple(tuple(B(i) for i in row) for row in wk)==selected
        assert bare(wnext)==F(u(k+1))
        if k<=2:
            ur=right(alpha)
            assert bare(ur)==u(k+1)
            assert bare(up)==F(bare(ur))
            # The other projection over B insertions has the same selected residuals.
            ar,r=left(ur,k+1)
            bu=put(up,OLD,right(at(up,OLD)))
            assert ar==bu and r==actual
        selected=actual
        fresh=at(wnext,OLD)
        alpha=at(up,OLD)
        z=vis(z,actual)
        assert z==at(alpha,ARG+OLD*m*(k+1))
        assert z!=at(alpha,END)
        M=mass(actual[-1][0])
        assert M>=4**(m*(k+1)-1)
        if k in (1,2,limit):
            print("links",k,"openings",m*(k+1),"last",M,"DAG",len(nodes))
    return z
if __name__=="__main__":
    run(2,7)
    run(3,3)
