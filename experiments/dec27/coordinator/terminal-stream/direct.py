"""Finite checks of the stream and changing terminal, using de Bruijn syntax.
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



# The checked head, marker and stream use the same B in each check.
H=a(B,M,B,D,I)
assert hs(P,1)==a(H,P)
assert list(selects(P,red))==['']
k,x=map(v,['k','x'])
G=bind('k x',pair(x,a(k,k,a(H,x))))
def stream(t):return a(G,G,t)
def old(t):return pair(P,t)
S=stream(P)
def pref(n,t=S):
    for i in range(n):t=old(t)
    return t

def read(t,n):
    # no delta or decoder work. Read only the stream's visible pairs.
    for j in range(n+1):
        if nodes[t][0]!='L':
            paths=[]
            for _ in range(2):
                paths.append(head(t))
                t=step(t,{paths[-1]})
            assert paths==['0','']
        assert nodes[t][0]=='L' and node(t,'000')==v(0)
        if j==n:return node(t,'001')
        t=node(t,'01')
    raise AssertionError

def by_origin(t):
    # Count the H operators followed by literal P at this coordinate.
    n=0
    while t!=P:
        assert nodes[t][0]=='@' and node(t,'0')==H
        t=node(t,'1')
        n+=1
    return n

def slots(t):
    # These are the terminal occurrences concealed in the prefixed stream.
    p=''
    while t!=S:
        assert t==pair(P,node(t,'01'))
        p+='01';t=node(t,'01')
    return p

def join(n):
    # Two explicit common endpoints. Supply i operates at the j-th head
    # or the final tail exactly when j >= i. All selected nodes must be P.
    left=pref(n)
    right=S
    q=''
    for i in range(n):
        for _ in range(2):right=step(right,{head(right,q)})
        q+='01'
    assert slots(left)=='01'*n
    for i in range(1,n+1):
        paths={'01'*j+'001'+'1'*(i-1) for j in range(i,n)}
        paths.add('01'*n+'1'+'1'*(i-1))
        assert all(node(left,p)==P and red(node(left,p)) for p in paths)
        left=step(left,paths)
    assert left==right
    return left

for n in range(18):
    assert by_origin(read(S,n))==n
    assert by_origin(read(pref(n),n))==0
    assert by_origin(read(join(n),n))==n
print('18 coordinate checks and direct joins, shifts 0..17')

# The finite placeholder wrap uses the five/three body without its
# arithmetical installation. No equality to a recursive K is tested.
def wrap(t):return listing(pair(t,I))
def C(t):return a(omega,wrap(t),V(P),P)
def field(d,z,r):return a(omega,d,listing(pair(d,z)),r)
cc=listing(pair(S,delta))
def seed(e):
    return bind('k x',field(cc,a(k,k,pref(e,x)),C(x)))
def driver(e,n):
    L=seed(e)
    return a(L,L,pref(n))

for e in range(1,9):
    for n in range(11):
        t=driver(e,n)
        expected=field(cc,driver(e,n+e),C(pref(n)))
        assert hs(t,2)==expected
        # A concurrent step in the state must reach the same visible and
        # pending occurrences as the corresponding step before opening.
        c=slots(pref(n))
        u=step(t,{'0','1'+c+'1'})
        updated=step(pref(n),{c+'1'})
        L=seed(e)
        assert hs(u,1)==field(cc,a(L,L,pref(e,updated)),C(updated))
print('88 two-supply driver checks, each also with a simultaneous marker opening')

# Extremal arithmetic. Price budget i is spent on the left. Each
# response can use a fresh stock identity and pay up to the ceiling.
def possible(i,n,e,M):
    depth=0
    while n<=i+M:
        i+=M;n+=e;depth+=1
    return depth
count=0
for M in range(12):
    for e in range(M+1,M+10):
        for n in range(16):
            for i in range(19):
                d=possible(i,n,e,M)
                assert d==max(0,(i+M-n)//(e-M)+1)
                count+=1
print(count,'extremal lengths tested for e > M')
