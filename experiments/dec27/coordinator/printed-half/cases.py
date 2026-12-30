"""Checks the one-use specialization payment in finite-control terms.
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

# B H -> H M H D I (H H) -> I. None of the supplies can
# meet the B,B test.
H=bind('s1 s2 s3 s4 s5',I)
assert hs(a(B,H),6)==I
pi=bind('l r',v('l'))
tag1=I
tag2=delta
z,k,t,g=map(v,['Z1','K1','T1','g'])
def decode(z):return a(z,H)
@cache
def compile_guarded(u):
    r,*s=nodes[u]
    if r=='v':return u
    if r=='L':return l(compile_guarded(s[0]))
    return a(decode(z),compile_guarded(s[0]),compile_guarded(s[1]))

# One parallel contraction of the modified applications after
# first developing their individual guards, never their operands.
@cache
def restore(u):
    if u==a(B,H):return hs(u,6)
    r,*s=nodes[u]
    if r=='v':return u
    return mk(r,*(restore(x) for x in s))
@cache
def identity_round(u):
    r,*s=nodes[u]
    if r=='v':return u
    if red(u) and s[0]==I:return identity_round(s[1])
    return mk(r,*(identity_round(x) for x in s))

def pending(u):
    seen={u}
    todo=[u]
    ready=set()
    while todo:
        w=todo.pop()
        assert nodes[w][0]=='@' and nodes[w][2]==B
        if red(w):ready.add(w)
        for p in selects(w,red):
            if not p:continue
            nxt=step(w,{p})
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return seen,ready

def run(Gamma,L,style):
    c=Gamma(B)
    def frame(old):return a(omega,c,listing(old,True),P)
    def packet(y):return a(g,pair(c,y))
    def rep(k,t):return a(k,k,t,g,B)
    code=compile_guarded(frame(rep(k,t)))
    cmd=bind('K1 T1 g Z1',a(g,pair(Gamma(z),code)))
    assert normal(cmd)
    # lambda packet. L (packet pi_1)
    pick=bind('packet',a(L,a(v('packet'),pi)))
    def Z(t):return frame(rep(cmd,t))
    prefixes=[]
    for tag in (tag1,tag2):
        ps,last=pending(rep(cmd,tag))
        assert last and not any(ps & s for s in prefixes)
        prefixes.append(ps)
        for w in last:
            q=nodes[w][1]
            u=fill(q,'g',pick)
            # Normal-order the specialized operator to the known B
            i=0
            while u!=B:
                assert i<45 and nodes[u][0]=='L'
                u=step(u,{next(selects(u,red))})
                i+=1
            r=step(w,{''})
            # Only C is activated in the second pair component.
            assert nodes[r][:2]==('@',g)
            body=nodes[nodes[r][2]][1]
            assert nodes[body][0]=='@'
            assert nodes[nodes[body][1]][2]==c
            y=nodes[body][2]
            assert identity_round(restore(y))==Z(tag)
            assert r!=packet(Z(tag))
        print(style,'tag',measure(tag)[0],'pending',len(ps),'ready',len(last),'specialization',i)
    # unrestricted nonnormal tag in which one contraction can
    # occur before the command gets to its last supply.
    raw=a(I,I)
    children,ready=pending(rep(cmd,raw))
    assert ready and len(ready)>=2
    assert hs(rep(cmd,raw),3) in ready and hs(rep(cmd,I),3) in ready
    print(style,'unreduced',len(children),'ready',len(ready))

run(lambda r:r,B,'B')
run(lambda r:pair(r,I),bind('p',a(B,a(v('p'),pi))),'pair')
run(lambda r:a(r,M,r,D,I,a(r,r)),I,'opened')
print("All finite-control specializations and literal recoveries passed.")
