"""Finite checks of the feedback construction, using de Bruijn syntax.
The numerical deliveries and outer tester use explicit finite substitutes.
Literal de Bruijn application, no extensional equations."""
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


# Finite data in place of compiled programs. All free names here are
# string tags, all binder indices integers.
def pair(z,y):return bind('h',a(v('h'),z,y))
def listing(payload,whole=False):
    f,b,k,x,u,g=map(v,'fbkxug')
    succ=bind('e c',a(v('c'),k))
    ff=bind('f b k x u',a(f,f,b,k,a(g,k),a(f,f,b,succ,x,a(b,f,b,succ),u)))
    bb=bind('f b k',a(f,f,b,succ,a(g,a(k,k)),a(b,f,b,succ),a(b,f,b,k)))
    return bind('g',a(ff,ff,bb,I,payload if whole else a(g,payload),a(bb,ff,bb,I)))
def guard(t):
    k,*s=nodes[t]
    if k=='v':return a(v('s'),v('s')) if t==v('hole') else t
    if k=='L':return l(guard(s[0]))
    return a(v('j'),guard(s[0]),guard(s[1]))

def fill(t,name,rhs):
    return plug(close(t,name),rhs)

M=bind('i l d',v('d'))
K=bind('c',a(v('c'),I,delta))
V=lambda t:listing(pair(K,t))
D=bind('j r s t u',a(v('j'),delta,delta,guard(K),guard(V(v('hole')))))
def L(q,m=M,d=D,i=I):
    x=v('rho')
    return bind('rho',a(x,m,q,d,i,a(x,x)))
rho=v('rho')
B=L(rho)
P=a(B,B)
F=lambda t:a(omega,K,V(t),P)
assert normal(B)
assert not list(occurs(B,v('hole')))




def half(t):return L(rho,i=t)
def pp(t):return a(half(t),half(t))
def hh(t):return a(half(t),M,half(t),D,t)
def gen(t):
    k,z=v('k'),v('z')
    return bind('k z',pair(z,a(k,k,a(hh(t),z))))
def stream(t):return a(gen(t),gen(t),pp(t))
def push(t,n,x):
    for _ in range(n):x=pair(pp(t),x)
    return x
def key(t,x):return listing(pair(listing(pair(t,x)),I))
def tip(t,x):return a(omega,key(t,x),V(P),P)
def field(c,x,y):return a(omega,c,listing(pair(c,x)),y)
def base(e,t,c):
    k,z=v('k'),v('z')
    return bind('k z',field(c,a(k,k,push(t,e,z)),tip(t,z)))
def driver(e,t,c,n=0):
    b=base(e,t,c)
    return a(b,b,push(t,n,stream(t)))

alias=a(l(v(0)),I)
other=bind('r',a(I,v('r')))
tags=(I,delta,alias,other,omega)
assert pp(I)==P
assert normal(half(delta)) and half(delta)!=B
assert hs(pp(delta),1)==a(hh(delta),pp(delta))
assert hs(alias,1)==I and step(other,{'0'})==I
assert hs(omega,1)==omega
# Replaying an identity spelling inside all copies in the stream.
for t,p in [(alias,''),(other,'0')]:
    starts=set(occurs(stream(t),t))
    assert starts
    assert step(stream(t),{s+p for s in starts})==stream(I)

# A literal single link repeated at every level, with two constant
# payloads. No numeral interpreter. Use actual contractions F^5 and G^3.
def links(old,left,right):
    f,b,k,x,u,g=map(v,'fbkxug')
    succ=bind('e c',a(v('c'),k))
    ff=bind('f b k x u',a(f,f,b,k,a(g,left),a(f,f,b,succ,x,a(b,f,b,succ),u)))
    bb=bind('f b k',a(f,f,b,succ,a(g,right),a(b,f,b,succ),a(b,f,b,k)))
    return bind('g',a(ff,ff,bb,I,a(g,old),a(bb,ff,bb,I)))
def expand(t,path,n):
    for _ in range(n):t=step(t,{head(t,path)})
    return t
def link(t,i):
    left=pair(t,stream(t))
    x=links(left,left,I); y=links(I,left,I)
    p='0'
    for _ in range(i):
        x=expand(x,p,5);y=expand(y,p,5)
        p+='10'
    x=expand(expand(x,p,5),p+'11',3)
    y=expand(y,p,10)
    assert x==y

# Uniform Z and q are closed terms. q is an arbitrary syntactic test
# placeholder. Its own output is deliberately never evaluated.
def fix(f):
    m=bind('w',a(f,a(v('w'),v('w'))))
    return a(m,m)
q=bind('m',pair(delta,v('m')))
def setup(e):
    Z=bind('tag key',driver(e,v('tag'),v('key')))
    d=bind('y tag',a(Z,v('tag'),a(q,a(v('y'),v('tag')))))
    assert measure(Z)[2]==0 and measure(d)[2]==0
    return Z,fix(d)

for t in tags:
    for i in range(7):link(t,i)
    assert hs(pp(t),1)==a(hh(t),pp(t))
    assert hs(stream(t),2)==pair(pp(t),a(gen(t),gen(t),a(hh(t),pp(t))))
    for e in range(1,7):
        Z,Y=setup(e)
        y=a(Y,t)
        c=a(q,y)
        assert hs(y,3)==a(Z,t,c)
        assert hs(y,5)==driver(e,t,c)
        for j in range(6):
            expected=field(c,driver(e,t,c,j+e),tip(t,push(t,j,stream(t))))
            assert hs(driver(e,t,c,j),2)==expected
print('5 closed tags including 2 identity spellings under different scopes and Omega')
print('2 simultaneous stream substitutions and 35 direct five/three link joins')
print('30 closed feedback loops and 180 exact driver openings')
print('Finite templates only. No test of the simultaneous numeric program indices.')
