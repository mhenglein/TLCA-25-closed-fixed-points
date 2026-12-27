"""Finite tree digests, with identical subterms internally shared. No beta rules."""
import hashlib
from functools import cache,lru_cache
import install_v2 as src
nodes=[]
@cache
def node(tag,*a):
    if len(nodes)>=850000: raise RuntimeError('UNKNOWN memory cap')
    if tag=='v':
        raw=tag+str(a[0])
        free=a[0]+1
        normal=True
        n=1
    else:
        raw=tag+''.join(nodes[i][2] for i in a)
        free=max(0,max(nodes[i][3] for i in a)-(tag=='l'))
        normal=all(nodes[i][4] for i in a) and (tag=='l' or nodes[a[0]][0]!='l')
        n=1+sum(nodes[i][5] for i in a)
    nodes.append((tag,a,hashlib.sha256(raw.encode('ascii')).hexdigest(),free,normal,n))
    return len(nodes)-1
def V(i):return node('v',i)
def L(x):return node('l',x)
def A(x,*ys):
    for y in ys:x=node('a',x,y)
    return x
def emit(n,x):
    print(n,*nodes[x][2:],flush=True)
def read(t):
    if isinstance(t,int): return V(t)
    return (L if len(t)==1 else A)(*map(read,t))
def readnamed(t):return read(src.db(t))
Id,Pi,Sg,Delta=map(readnamed,(src.I,src.pi,src.sg,src.delta))
@cache
def numeral(n):
    return Pi if n==0 else L(L(A(V(0),numeral(n-1))))
@cache
def quote(t):
    tag,a=nodes[t][:2]
    if tag=='v': body=A(V(2),numeral(a[0]))
    elif tag=='l': body=A(V(1),quote(a[0]))
    else: body=A(V(0),*map(quote,a))
    return L(L(L(body)))
def varsPlus(env,n): return tuple(j+n for j in env)
# Stream both the open fragment and its j-guarded copy. At either
# insertion point j has index t+8. No semantic sharing in reductions.
def leaf(n):return hashlib.sha256(('v'+str(n)).encode()).hexdigest(),1
def box0(m):return hashlib.sha256(('l'+m[0]).encode()).hexdigest(),m[1]+1
def join(m,n):return hashlib.sha256(('a'+m[0]+n[0]).encode()).hexdigest(),m[1]+n[1]+1
def two(m):return box0(box0(m))
pp=two(leaf(1))
special={}
def rawpart(t,td):
    def gpair(d,m,n):
        r=leaf(d)
        j=leaf(d+8)
        return (join(join(join(r,pp),two(m[0])),two(n[0])),
                join(join(j,join(join(j,join(join(j,r),pp)),two(m[1]))),two(n[1])))
    def step(t,d,env):return go(t,d,env[:nodes[t][3]])
    @lru_cache(120000)
    def go(t,d,env):
        tag,a=nodes[t][:2]
        if tag=='v':
            x=leaf(env[a[0]]+4)
            return gpair(d,gpair(d+2,(x,x),(pp,pp)),(pp,pp))
        if tag=='l':
            return tuple(map(box0,step(a[0],d+1,(0,)+varsPlus(env,1))))
        return gpair(d,step(a[0],d+2,varsPlus(env,2)),tuple(map(two,step(a[1],d+4,varsPlus(env,4)))))
    result=step(t,td,())
    go.cache_clear()
    idx=len(nodes)
    for k,(h,n) in enumerate(result): nodes.append(('a',(),h,td+1+8*k,True,n))
    special[idx]=idx+1
    return idx
def fieldList(u,w,c,x):
    @cache
    def fill(t,d):
        tag,a=nodes[t][:2]
        if tag=='v':
            n=a[0]
            if n<d:return t
            if n==d:return u
            if n==d+1:return w
            if n==d+2:return c if nodes[c][3]==0 else V(d+nodes[c][1][0])
            assert n==d+3
            if x==A(V(0),V(0)):return A(V(d),V(d))
            return x if nodes[x][3]==0 else V(d+nodes[x][1][0])
        if tag=='l':return L(fill(a[0],d+1))
        return A(fill(a[0],d),fill(a[1],d))
    return fill(read(src.frame()),0)
@cache
def protect(t,d):
    if t in special:
        assert nodes[t][3]+8==d+5
        return special[t]
    tag,a=nodes[t][:2]
    if tag=='v':
        return A(V(d+2),V(d+2)) if a[0]==d else t
    if tag=='l': return L(protect(a[0],d+1))
    return A(V(d+4),protect(a[0],d),protect(a[1],d))
def run(k,u,w):
    left,right=rawpart(u,11),rawpart(w,9)
    def field(c,x): return fieldList(left,right,c,x)
    v=field(k,V(0))
    d=L(L(L(L(L(A(V(4),Delta,Delta,protect(k,0),protect(v,0)))))))
    x=V(0)
    b=L(A(x,L(L(L(x))),x,d,Id,A(x,x)))
    p=A(b,b)
    def f(c,x):return A(Delta,Delta,c,field(c,x),p)
    r=L(f(V(1),A(x,x)))
    rk=L(f(k,A(x,x)))
    return b,p,L(L(f(V(1),x))),L(A(r,r)),A(rk,rk),f(k,p)
def test():
    tiny=(src.pi,src.parse('[x y.x (y x)]'),src.delta)
    k,u,w=tiny
    half=src.half(k,src.listterm(u,w,src.pair(k,'?old')))
    assert nodes[run(*map(readnamed,tiny))[0]][2:]==nodes[readnamed(half)][2:]
    for t in (src.pi,src.I,src.delta,*tiny):
        assert read(src.data(src.db(t)))==quote(readnamed(t))
def actual():
    test()
    h=read(src.kernel()); k=read(src.key())
    u=A(h,quote(h),quote(k),Pi)
    w=A(h,quote(h),quote(k),Sg)
    for n,t in zip(['K','H','front','back'],[k,h,u,w]):emit(n,t)
    for n,t in zip(['half','P','Hrow','b','b(K)','F_K(P)'],run(k,u,w)):
        emit(n,t)
        assert not nodes[t][3]
        assert nodes[t][4]==(n=='half')
    print('unique nodes including intermediates',len(nodes))
if __name__=='__main__':actual()
