"""Direct de Bruijn controls for the dummy stack and the exact slot.
The list here has a partial left supply, one print and one old packet,
not the recursive list. Bounded controls do not establish the theorem."""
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


def hs(x,num):
    for _ in range(num): x=step(x,{head(x)})
    return x

@cache
def par(t):
    k,*s=nodes[t]
    if k=='v': return {t}
    if k=='L':return {l(i) for i in par(s[0])}
    out={a(i,j) for i in par(s[0]) for j in par(s[1])}
    if nodes[s[0]][0]=='L':
        out.update(plug(i,j) for i in par(nodes[s[0]][1]) for j in par(s[1]))
    return out

def steps(t,n):
    f={t}
    for _ in range(n):
        f=set().union(*(par(t) for t in f))
    return f

def delay(P,k):
    for _ in range(k): P=l(P)
    for _ in range(k): P=a(P,I)
    return P
def pair(d,x):
    return bind('h',a(v('h'),d,x))
def unpack(t):
    if nodes[t][0]!='L':return
    u=nodes[t][1]
    if nodes[u][0]!='@' or nodes[nodes[u][1]][0]!='@':return
    g,b=nodes[u][1:]
    if nodes[g][1]!=v(0):return
    d=nodes[g][2]
    if measure(d)[2] or measure(b)[2]:return
    return d,b
def visible(u,depth=0):
    k,*s=nodes[u]
    if k=='v':return set()
    out=set()
    if k=='@' and s[0]==v(depth):
        p=unpack(s[1])
        if p:out.add(p)
    for t in s:out.update(visible(t,depth+(k=='L')))
    return out
def offers(m):
    assert nodes[m][0]=='L'
    return visible(nodes[m][1])
D=l(l(v(1)))
def mock(d,x):
    # Closed alternate packet and a still-pending packet dependent on index r.
    b=v('b')
    return bind('b',a(bind('r w',a(v('w'),a(b,pair(v('r'),I)),
           a(b,pair(I,D)))), D,a(b,pair(d,x))))
def main():
    H=bind('x',a(omega,D,a(v('x'),v('x'))))
    P=a(H,H)
    k1=k2=k3=0
    for i in range(1,13):
        d=delay(P,i)
        assert P in steps(d,i)
        f={d}
        for j in range(i):
            assert all(nodes[t][0]=='@' and nodes[t][2]==I for t in f)
            assert not f.intersection(steps(P,3))
            k1+=len(f)
            f=set().union(*(par(t) for t in f))
    # A missing condition. If P is allowed arbitrary I arguments, a
    # zero-headed terminal can already expose the chosen shape.
    assert nodes[a(omega,I)][2]==I
    tags=[I,D,a(I,D),omega]
    for key in [I,D]:
        for old in tags:
            R=mock(key,old)
            f=steps(R,3)
            for u in f:
                k2+=1
                oh=offers(u)
                assert any(d==key and t in steps(old,3) for d,t in oh)
                assert all((d==key and t in steps(old,3)) or
                  (d==D and t==I) or (d==I and t==D) for d,t in oh)
    k,u,t=(v(n) for n in ('k','u','t'))
    sig=lambda m:a(v('decoder'),m)
    suc=lambda m:pair(I,m)
    for key in [I,D]:
        U=bind('k u t',a(omega,key,mock(key,a(k,k,suc(u),t)),sig(u)))
        idx=D
        for n in range(20):
            for tag in tags:
                z=a(U,U,idx,tag)
                expect=a(omega,key,mock(key,a(U,U,suc(idx),tag)),sig(idx))
                assert hs(z,3)==expect
                assert all(nodes[hs(z,i)][2]==tag for i in range(3))
                k3+=1
            idx=suc(idx)
    print(k1,"stack endpoints,",k2,"partially open list checks,",k3,"driver controls")
if __name__=="__main__":main()
