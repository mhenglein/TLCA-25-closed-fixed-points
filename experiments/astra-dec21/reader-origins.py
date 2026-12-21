"""Finite independent controls only. No repository imports or file writes.
Labels are multisets of indeterminates plus 0 (the unit of contraction).
f,g are inert placeholders. Test bodies are small, explicitly listed below.
"""
from collections import Counter
from dataclasses import dataclass, replace
from itertools import count
from sys import version, setrecursionlimit
setrecursionlimit(10000)

# Named surface syntax, then nameless execution.
def ap(x,*xs):
    for y in xs: x=('A',x,y)
    return x
def lam(ns,x):
    for n in reversed(ns.split()): x=('L',n,x)
    return x
I=lam('i','i')
J=lam('j y',ap('j','y'))
K=lam('k y','k')
C=lam('u v w',ap('u','w',ap('v','w')))
def O(c,s,r,q):
    return ap(q,J,I,I,I,ap(q,J,c,K,I,s,ap(r,r,q)))
D=lam('r q',O(C,'r','r','q'))
d0=lam('r q',ap(lam('s',O(C,'s','r','q')),'r'))
W=lam('_',I)
Z=lam('t d q',O('letter','t','t','q'))
V=lam('j letter k i',ap('k',I,W,Z))
select=lam('a b c','a')
arg=lam('j c k i t',ap('t','c'))
g=ap('e',select,arg)
def build(a,c):
    if isinstance(a,str): return a
    if a[0]=='A':
        return ap(c,lam('_',build(a[1],c)),lam('_',build(a[2],c)),I)
    return ap(c,lam(a[1]+' _',build(a[2],c)),I)
def ask(Q,once):
    c='picked' if once else g
    rest=ap('e',build(D,c),V,ap(c,lam('_',build(Q,c)),I))
    return lam('e h',ap(lam('picked',rest),g) if once else rest)
def bracket(x,t):
    if isinstance(t,str):return 'i' if x==t else ap('k',t)
    return ap('c',bracket(x,t[1]),bracket(x,t[2]))
def compile_tree(m):
    if isinstance(m,str):return m
    if m[0]=='L':return bracket(m[1],compile_tree(m[2]))
    return ap(compile_tree(m[1]),compile_tree(m[2]))
def quote(m):
    if isinstance(m,str):
        assert m in ('i','k','c')
        return m
    return ap('j',quote(m[1]),quote(m[2]))
def code(u):
    program=compile_tree(lam('E X A',ap('A','E',u)))
    return lam('j c k i',quote(ap('c','i','i','i',ap('k','i','i'),program)))
def field(t):
    return ap('f','f','g','a',lam('h',ap('h',I)),ap('a',t),
              ap('g','f','g','a',lam('h',ap('h',I))))
def seed(tag):return lam('ell val a',ap('a',tag,field(ap('ell','ell','val'))))
x0=ap(seed(d0),seed(d0),I)
U0=ap(seed(D),seed(d0),I)
@dataclass(frozen=True)
class N:
    kind:str
    kids:tuple=()
    v:object=None
    site:int=0
    charge:tuple=()
def db(t,env=()):
    if isinstance(t,str):return N('v',v=env.index(t) if t in env else t)
    if t[0]=='L':return N('l',(db(t[2],(t[1],)+env),))
    return N('a',(db(t[1],env),db(t[2],env)))
def mark(t,c):
    i=next(c)
    return replace(t,site=i,charge=(i,),kids=tuple(mark(k,c) for k in t.kids))
def tree(t):
    if not t.kids:return t.v
    return (t.kind,*(tree(k) for k in t.kids))
def nodes(t,p=()):
    yield p,t
    for i,k in enumerate(t.kids):yield from nodes(k,p+(i,))
def at(t,p):
    for i in p: t=t.kids[i]
    return t
def put(t,p,x):
    if not p:return x
    z=list(t.kids)
    z[p[0]]=put(z[p[0]],p[1:],x)
    return replace(t,kids=tuple(z))
def inc(t,extra):return replace(t,charge=tuple(sorted(t.charge+extra)))
def shift(t,k,l=0):
    if k==0:return t
    if t.kind=='v':
        return replace(t,v=t.v+k) if isinstance(t.v,int) and t.v>=l else t
    return replace(t,kids=tuple(shift(x,k,l+(t.kind=='l')) for x in t.kids))
def sub(t,r,j=0):
    if t.kind=='v':
        if isinstance(t.v,int):
            if t.v==j:return inc(shift(r,j),t.charge)
            if t.v>j:return replace(t,v=t.v-1)
        return t
    return replace(t,kids=tuple(sub(x,r,j+(t.kind=='l')) for x in t.kids))
def fire(t):
    assert t.kind=='a' and t.kids[0].kind=='l'
    op,b=t.kids
    return inc(sub(op.kids[0],b),t.charge+op.charge+(0,))
def wh1(t):
    assert t.kind=='a'
    if t.kids[0].kind=='l':return fire(t)
    return replace(t,kids=(wh1(t.kids[0]),t.kids[1]))
def wh(t):
    while True:
        u=t
        while u.kind=='a': u=u.kids[0]
        if t.kind!='a' or u.kind!='l':return t
        t=wh1(t)
def nf(t):
    t=wh(t)
    return replace(t,kids=tuple(nf(k) for k in t.kids))
def fireat(t,p):return put(t,p,fire(at(t,p)))
def nexts(t,n):
    for _ in range(n):t=wh1(t)
    return t
def only(t,b):
    v=[(p,x) for p,x in nodes(t) if x.kind==b.kind and tree(x)==tree(b)]
    assert len(v)==1
    return v[0]
tag=(0,0,0,0,1) # tag path within a seed
def trace(Q,once):
    z=mark(db(ap(x0,ask(Q,once))),count(1))
    pt=(0,0,0)+tag
    assert tree(at(z,pt))==tree(db(d0))
    location=pt+(0,0)
    root_red=at(z,location).site
    cc=only(at(z,pt),db(C))[1]
    four={at(cc,p).site:k for k,p in enumerate([(0,0,0),(0,0),(0,0,0,0,1),(0,0,0,1,1)])}
    def convert(t,e):
        t=nexts(t,5) # two seed contractions, field, two receiver arguments
        if once:
            got=wh(t.kids[1])
            assert replace(got,charge=cc.charge)==cc, 'C changed internally during extraction'
            t=fire(put(t,(1,),got))
        t=put(t,(0,0,1),nf(at(t,(0,0,1))))
        t=put(t,(1,),nf(at(t,(1,))))
        assert tree(t)==tree(db(ap(e,D,V,Q)))
        return t
    a=nexts(convert(z,d0),2)
    a=put(a,(0,0,0),wh(at(a,(0,0,0))))
    assert tree(a)==tree(db(ap(D,D,Q)))
    assert [p for p,t in nodes(a) if t.site==root_red]==[(0,)]
    b=fireat(z,location)
    assert tree(b)==tree(db(ap(U0,ask(Q,once))))
    b=convert(b,D)
    for n in range(60):
        if tree(b)==tree(wh1(a)):break
        b=wh1(b)
    else: raise AssertionError('P1 not reached')
    assert b==wh1(a), 'ancestry or affine weights disagree'
    def check(u,depth=0,ef=False):
        k=four[u.site]
        expected={'a':0,'l':1,'v':3 if ef and u.v==depth-1 else 2}[u.kind]
        assert k==expected,(k,expected,depth)
        for v in u.kids:check(v,depth+(u.kind=='l'),ef)
    R=at(a,(0,1))
    T=at(a,(1,))
    check(R)
    check(T,ef=True)
    colors=lambda term: sorted(Counter(four[x.site] for _,x in nodes(term)).items())
    assert len(colors(T))==4
    print('once',once,'R',colors(R),'Q',colors(T),'steps D D V Q to P1',n,
          'marked beta residual, full ancestry and affine weights PASS')
def early(n):
    x=mark(db(x0),count(1))
    t=(0,0)+tag+(0,0)
    u=fireat(x,t)
    assert tree(u)==tree(db(U0))
    x=only(nexts(u,2),db(x0))[1]
    for _ in range(n):
        a=nexts(fireat(x,t),2)
        b=fireat(nexts(x,2),(0,0,1,0,0))
        assert a==b
        x=only(b,db(x0))[1]
        assert tree(fireat(x,t))==tree(db(U0))
    print(n,'early exchanges, full ancestry and affine weights PASS')
if __name__=='__main__':
    print(version)
    for body in ['X',ap('A','E','X'),lam('b',ap('b','X','A'))]:
        for once in (True,False):trace(code(body),once)
    early(12)
