"""Finite checks for the neutral command. Fast beta tests are only controls.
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


def reduce_to(t,target,n=80):
    for i in range(n+1):
        if t==target:return i
        p=next(selects(t,red),None)
        assert i<n and p is not None, (i,p)
        t=step(t,{p})

def peel(t):
    # expose the first omega head, including work under the binders.
    lam=0
    for i in range(32):
        while nodes[t][0]=='L':
            lam+=1
            t=nodes[t][1]
        arity=0
        u=t
        while u!=omega and nodes[u][0]=='@':
            u=nodes[u][1]
            arity+=1
        if u==omega:
            return lam,arity,i
        t=hs(t,1)
    raise AssertionError('missing head')

arg=[M,B,D,I,P]
for n in range(1,6):
    r=peel(a(B,*arg[:n]))
    assert r[:2]==(max(0,4-n),2+int(n==5))
    print('prefix',n,'lambdas, omega arity, head steps',r)

# Feeding the packet a selector obtained by inspecting the same packet.
# At free r, success must be literal after reducing beneath arguments.
r,h,q,c,z,g,xx=map(v,['r0','sel','q0','c0','z0','g0','xx0'])
target=a(r,M,r,D,I,a(r,r))
a0=bind('c0 z0 lhs rhs',a(c,I))
test=bind('q0',a(q,a(q,a0)))
proj=bind('g0',a(g,target))
pk=bind('sel',a(h,proj,omega))
good=bind('r0',a(test,pk))
assert normal(target)
print('repeat selector, open recovery', reduce_to(good,B))
gate=bind('r0',a(xx,pk))
assert fill(gate,'xx0',test)==good
out=a(xx,fill(pk,'r0',B))
assert hs(a(gate,B),1)==out
assert hs(a(fill(proj,'r0',B),I),2)==a(B,M,B,D,I,P)
assert hs(P,1)==a(B,M,B,D,I,P)

# Reverse the accessible field and the discarded component. The
# returning payload only needs to reach P on the empty stack up to beta.
proj2=bind('c0 z0',z)
back=bind('q0',a(q,proj2))
pk2=bind('sel',a(h,omega,target))
print('second projection',reduce_to(bind('r0',a(back,pk2)),B))
for packet in (pk,pk2):
    stop=bind('q0',a(q,bind('c0 z0',P)))
    assert hs(a(stop,packet),4)==P
    # Free r is absent here and no reduction can introduce it.
    assert not list(occurs(hs(a(stop,packet),4),r))

# A selector-dependent spelling cannot be read as two constants before
# r is supplied. Under r=B both freely recover the specified fields.
A=bind('s1 s2 s3 s4 s5',I)
def pending(t):return a(r,A,t)
def old(t):return a(omega,t,listing(pair(t,omega)),P)
c0=listing(I)
z0=old(c0)
def use(t): return a(pending(bind('drop',t)),h)
tricky=bind('sel',a(h,use(c0),use(z0)))
x=fill(tricky,'r0',B)
ans=pair(c0,z0)
for i in range(2):
    # Work exactly at the two arguments, beneath the selector.
    path=['001','01'][i]
    for j in range(8):
        x=step(x,{head(x,path)})
assert x==ans
print('two hidden selector-dependent components restored at B')
