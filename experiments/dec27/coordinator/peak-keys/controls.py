"""Crossing keys in a finite de Bruijn control. Deterministic, no search oracle.
Tree primitives from the literal-target controls. Both a mock five-argument
half and a second one-argument half have only the opening rules tested here."""
from functools import cache,reduce
import sys
sys.setrecursionlimit(4000)
nodes=[]
@cache
def mk(tag,*subs):
    nodes.append((tag,)+subs)
    return len(nodes)-1
def v(n):return mk('v',n)
def l(t):return mk('L',t)
def a(t,*u):return reduce(lambda f,x:mk('@',f,x),u,t)
@cache
def close(t,name,d=0):
    k,*s=nodes[t]
    if k=='v':return v(d) if s[0]==name else t
    return mk(k,*(close(x,name,d+(k=='L')) for x in s))
def bind(ns,t):
    for n in ns.split()[::-1]:t=l(close(t,n))
    return t
@cache
def lift(t,j,d=0):
    k,*s=nodes[t]
    if k=='v':
        c=s[0]
        return v(c+j) if type(c)==int and c>=d else t
    return mk(k,*(lift(x,j,d+(k=='L')) for x in s))
@cache
def plug(t,b,d=0):
    k,*s=nodes[t]
    if k=='v':
        i=s[0]
        if i==d:return lift(b,d)
        return v(i-1) if type(i)==int and i>d else t
    return mk(k,*(plug(x,b,d+(k=='L')) for x in s))
def red(t):
    k,*s=nodes[t]
    return k=='@' and nodes[s[0]][0]=='L'
def node(t,p):
    for j in p:t=nodes[t][int(j)+1]
    return t
def occurs(t,m,p=''):
    if t==m:yield p
    if nodes[t][0]!='v':
        for j,u in enumerate(nodes[t][1:]):
            yield from occurs(u,m,p+str(j))
def selects(t,test,p=''):
    k,*s=nodes[t]
    if test(t):yield p
    if k!='v':
        for j,u in enumerate(s):yield from selects(u,test,p+str(j))
def step(t,paths):
    if not paths:return t
    k,*s=nodes[t]
    assert k!='v' and all(not p or int(p[0])<len(s) for p in paths)
    subs=[step(u,{p[1:] for p in paths if p and p[0]==str(j)}) for j,u in enumerate(s)]
    if '' not in paths:return mk(k,*subs)
    assert red(t)
    f,x=subs
    return plug(nodes[f][1],x)
def head(t,path=''):
    u=node(t,path)
    while not red(u):
        assert nodes[u][0]=='@'
        u=nodes[u][1]
        path+='0'
    return path
@cache
def measure(t):
    k,*s=nodes[t]
    if k=='v':
        assert type(s[0])==int and s[0]>=0
        return 1,3+s[0],s[0]+1
    m=[measure(u) for u in s]
    return 1+sum(e[0] for e in m),2+sum(e[1] for e in m),max(0,max(e[2] for e in m)-(k=='L'))

I=l(v(0))
delta=l(a(v(0),v(0)))
omega=a(delta,delta)

def times(x,n,y):
    for _ in range(n):y=a(x,y)
    return y
def normal(t):
    return not any(True for _ in selects(t,red))



def hs(x,num):
    for _ in range(num):
        x=step(x,{head(x)})
    return x

def check(B,E,steps):
    assert normal(B) and normal(E) and hs(a(B,E),steps)==I
    r,w=map(v,['r','w'])
    left=bind('r',a(w,r,r,B))
    right=bind('r',a(w,B,r,r))
    expected=a(w,B,B,B)
    proof3=bind('x y z',a(B,v('y')))
    proof2=bind('x y',a(B,v('x')))
    checks=0
    for i in range(20):
        for half in [left,right]:
            assert normal(half)
            assert measure(bind('w',a(half,B)))[2]==0
            # Reconstruct the charge witness before supplying B.
            pay=plug(close(half,'w'),proof3 if i==0 else proof2)
            assert nodes[pay][0]=='L'
            assert l(hs(nodes[pay][1],4 if i==0 else 3))==B
            # The opening at each depth is the only redex. The B E
            # activation and the single identity are counted separately.
            cur=a(half,B)
            path=''
            for j in range(i,-1,-1):
                assert list(selects(cur,red))==[path]
                cur=step(cur,{path})
                if j:
                    path+='1'
                    assert node(cur,path+'00')==a(B,E)
                    for _ in range(steps+1):
                        cur=step(cur,{head(cur,path)})
            assert cur==expected and normal(cur)
            checks+=1
        assert left!=right
        expected=a(w,B,expected)
        left,right=[bind('r',a(w,r,a(r,E,t,B))) for t in (left,right)]
    return checks
E=bind('d p a b x',I)
B=bind('x',a(v('x'),bind('i l d',v('d')),v('x'),delta,I,a(v('x'),v('x'))))
print('exact charge and normalization traces',check(B,E,6)+check(l(a(v(0),a(v(0),v(0)))),l(I),2))

# Falsifiers. Disjoint and nested shared positions have common sources.
x,y,w=map(v,['x','y','w'])
for t in range(3,22):
    def make(i,j,u): return a(w,i,j,u,*([B]*(t-3)))
    for inner,out,left,right in [
        (make(x,y,B),B,make(x,B,B),make(B,y,B)),
        (make(x,y,B),x,make(x,x,B),make(B,y,B)),
    ]:
        peak=a(bind('x',a(bind('y',inner),out)),B)
        assert step(peak,{'00'})==a(bind('x',left),B)
        assert step(peak,{''})==a(bind('y',right),B)
print('nested and disjoint controls',2*19)
# With no r E guard, all layers open in one parallel round.
for i in range(1,32):
    h=a(bind('r',a(w,v('r'),v('r'),B)),B)
    f=a(w,B,B,B)
    for _ in range(i):
        h=a(bind('r',a(w,v('r'),h)),B)
        f=a(w,B,f)
    assert len(list(selects(h,red)))==i+1
    assert step(h,set(selects(h,red)))==f
print('unprotected parallel schedules',31)
