"""Compositional stats. Only construct the small sealed kernel and key.
S = (tree nodes, applications, sum of application depths in binders,
bit count including internal distances, outside reference multiplicities)."""
from pathlib import Path
from hashlib import sha256
from functools import cache
from collections import Counter
import re
def sha(x):return sha256(x.encode()).hexdigest()
here=Path(__file__).resolve().parents[2]
src=(here/'swarm/LB/candidate-v2.md').read_text()
assert sha(src)=='7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c'
code=src.split('```python\n')[1].split('```')[0]
assert sha(code)=='ad1ed73b313234736c96b2500027f011c7485f5bf19717c73a5a87572a045736'
spec={'__name__':'input_only'}
exec(code,spec)
def v(i):return (1,0,0,3,Counter({i:1}))
def a(x,y):return (1+x[0]+y[0],1+x[1]+y[1],x[2]+y[2],2+x[3]+y[3],x[4]+y[4])
def l(x,unused=False):
    f=Counter()
    for i,k in x[4].items():
        if unused or i=='t':f[i]+=k
        elif i>0:f[i-1]+=k
    return (1+x[0],x[1],x[2]+x[1],2+x[3]+f.total(),f)
def box(x):return l(l(x,True),True)
pi=l(l(v(1)))
def g(x,y):return a(a(a(v('t'),pi),box(x)),box(y))
gpi=pi
def tv(i):return g(g(v(i),gpi),gpi)
def ta(x,y):return g(x,box(y))
# Compose summary for G(tr(t)) directly. Parallel components give ordinary syntax
# digest, ordinary stats and transformed stats for the same unexpanded term.
def V(i):return (sha('v'+str(i)),v(i),tv(i))
def A(x,y):return (sha('a'+x[0]+y[0]),a(x[1],y[1]),ta(x[2],y[2]))
def L(x):return (sha('l'+x[0]),l(x[1]),l(x[2]))
@cache
def num(i):return L(L(V(1))) if not i else L(L(A(V(0),num(i-1))))
@cache
def calc(t,data=False):
    if isinstance(t,int):w=A(V(2),num(t)) if data else V(t)
    elif len(t)==1:
        x=calc(t[0],data)
        w=A(V(1),x) if data else L(x)
    else:
        x,y=(calc(z,data) for z in t)
        w=A(A(V(0),x),y) if data else A(x,y)
    return L(L(L(w))) if data else w
def inputs():
    K,H=spec['key'](),spec['kernel']()
    assert len(K)==1
    k,h=calc(K),calc(H)
    root=A(A(h,calc(H,True)),calc(K,True))
    U,W=A(root,L(L(V(1)))),A(root,L(L(V(0))))
    for name,obj in [('K',k),('H',h),('U₀',U),('W₀',W)]:
        digest,raw,trans=obj
        assert not raw[4] and set(trans[4])=={'t'}
        assert re.search(r'^    '+name+r' +'+digest+r' +'+str(raw[0])+r'$',src,re.M)
        print(name,digest,raw[:4],'Gtr',trans)
    return {'K':k[1],'U':U[2],'W':W[2]}
if __name__=='__main__':inputs()
