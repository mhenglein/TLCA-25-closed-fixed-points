"""Controls for last whole contractions and old-token paths, using de Bruijn syntax.
The mock tester and numerical programs are deliberately finite.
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




H=a(B,M,B,D,I)
assert hs(P,1)==a(H,P)
def delay(u):
    # The next chargeable head step only appears after an I supply.
    return bind('z',a(I,u,v('z')))
def many(t,n):
    for _ in range(n):t=delay(t)
    return t
def ordinary(p):
    u=a(many(B,p),B)
    for k in range(p-1,-1,-1):
        assert head(u)==''
        u=step(u,{''})
        assert u==a(I,many(B,k),B) and head(u)=='0'
        u=step(u,{'0'})
    assert u==P
def replay(p):
    u=a(many(B,p),B)
    # First expose all I supplies under the pending functions.
    wait={'0'+'001'*i+'00' for i in range(p)}
    assert all(node(u,p+'0')==I for p in wait)
    u=step(u,wait)
    # All p root supplies can now be fused into a single parallel step.
    roots={'00'*i for i in range(p)}
    assert all(red(node(u,p)) for p in roots)
    assert step(u,roots)==P
for n in range(1,33):
    ordinary(n);replay(n)
print('32 lengths, all literal last-whole endpoints agree')

# Check the actual ancestry in finite completed five/three exterior
# trees. The marker is a free name in a neutral pair. Use the genuine
# generators with finite constant raw mock programs. A full stage has
# a head root step after 5 supplies, a bare G after 3. Prefixes use
# fewer than 5 supplies. A child under a tail has one extra argument.
def block(t,p,n):
    for _ in range(n):t=step(t,{head(t,p)})
    return t
def incoming(t):
    (p,)=occurs(t,v('port'))
    assert p.endswith('101') # old payload is a pair inside the token
    return p
def verify(t):
    path=incoming(t)
    assert nodes[t][0]=='L'
    p='0'
    checks=[]
    while True:
        u=node(t,p)
        # One full stage in literal format at a root or a child.
        assert [len(head(block(u,'',i))) for i in range(5)]==[4,3,2,1,0]
        if path.startswith(p+'01'):
            assert node(t,p+'010')==v(0)
            assert path==p+'01101'
            return len(checks)
        assert path.startswith(p+'1')
        p+='1'
        while not path.startswith(p+'0'):
            assert path.startswith(p+'1')
            # Each time a complete child (the operator) and one tail.
            assert len(head(node(t,p)))==5
            p+='1'
        assert len(head(node(t,p)))==5
        p+='0'
        checks.append(p)
def generate(n,f,g):
    t=listing(pair(K,v('port')))
    for i in range(n):
        p=incoming(t)[:-5]
        for j in range(g):
            t=block(t,p+'1'*(j+1),3)
        for j in range(f):
            t=block(t,p,5)
    assert verify(t)==n
    return t
for n in range(7):
    for f in (1,2,3):
        for g in (0,1,2):
            generate(n,f,g)
print('63 finite five/three exteriors, arbitrary marker depth is proved separately')
