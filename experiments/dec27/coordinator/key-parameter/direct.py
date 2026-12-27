"""Direct closed and open de Bruijn controls for the added neutral
parameter. Uses a finite print-control list, no computability oracle."""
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
def dec(u):
    k,*s=nodes[u]
    if k=='v':return u
    if k=='L':return l(dec(s[0]))
    return a(v('j'),dec(s[0]),dec(s[1]))

D=l(I); K=bind('c',a(v('c'),I,D))
M=bind('i l d',v('d'))
D0=bind('j r s t u',a(v('j'),delta,delta,dec(K),I))
B0=bind('x',a(v('x'),M,v('x'),D0,I,a(v('x'),v('x'))))
P=a(B0,B0)
Tc=lambda c:a(omega,c,I,P)
assert normal(B0)
first=hs(P,6)
assert list(occurs(first,P))
def expose():
    t=P
    for _ in range(14):
        if t==Tc(K):return
        ps=list(occurs(t,P))
        # Advance all unguarded I supplies outside the terminal,
        # otherwise use the deterministic head step.
        sites={p for p in selects(t,red) if node(t,p+'0')==I and not any(p.startswith(k) for k in ps)}
        if not sites:sites={head(t)}
        t=step(t,sites)
    assert t==Tc(K)
expose()

def wrap(x,y):return bind('w',a(v('w'),x,y))

def V(z,payload):
    # A finite-control print uses the parameter explicitly.
    f,b,k,x,u,g=map(v,'fbkxug')
    succ=bind('e c',a(v('c'),k))
    ff=bind('f b k x u',a(f,f,b,k,a(g,a(k,z)),a(f,f,b,succ,x,a(b,f,b,succ),u)))
    bb=bind('f b k',a(f,f,b,succ,a(g,a(k,k,z)),a(b,f,b,succ),a(b,f,b,k)))
    return bind('g',a(ff,ff,bb,I,a(g,payload),a(bb,ff,bb,I)))
def exterior(c,z,y):
    return a(omega,z,c,V(z,wrap(c,y)),P)
def C(c,L):
    z=v('z')
    return bind('r t z',exterior(c,z,a(v('r'),v('r'),v('t'),a(z,L))))
def X(c,L,tag,z):return a(C(c,L),C(c,L),tag,z)
def delay(x,k):
    for _ in range(k):x=a(I,x)
    return x
def loop():
    tests=0
    z=v('z')
    for s in [I,D,K,omega]:
        for h in [0,1,3,7,9]:
            # h is the number of literal I wrappers only. They are
            # nested arguments, so they can be unwrapped together.
            c=delay(K,h);L=Tc(c)
            orig=X(c,L,s,z)
            assert not measure(bind('z',orig))[-1]
            u=orig
            z0=z
            for n in range(7):
                rec=X(c,L,s,a(z0,L))
                t=hs(u,3)
                assert t==exterior(c,z0,rec)
                assert len(list(occurs(t,rec)))==1
                z0=a(z0,L)
                assert node(z0,'0'*n+'1')==L
                u=rec;tests+=1
            guards={p for p in selects(orig,red) if node(orig,p+'0')==I}
            assert step(orig,guards)==X(K,Tc(K),s,z)
    print(tests,'three-step open levels and 20 simplifications')
    for h in [1,2,4,8,16,32,64]:
        # A two-binder false selector returns the last input.
        r=bind('x y',v('y'))
        out=K
        for _ in range(h):out=a(r,P,out)
        for _ in range(2):
            sel={p for p in selects(out,red) if node(out,p+'0') in (r,I)}
            out=step(out,sel)
        assert out==K
    print('two-round reset checks through depth 64')
if __name__=='__main__':loop()
