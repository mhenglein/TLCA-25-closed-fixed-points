"""Carrier and shallow-use controls, finite fillers only."""
import sys, pathlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
from replay import c,I,P,at,bind,head,app
from functools import lru_cache as memo

@memo(None)
def depth(t):
    if not isinstance(t,tuple):return 0
    if len(t)==1:return depth(t[0])
    return max(depth(t[0]),1+depth(t[1]))
def uses(b,d=0):
    if not isinstance(b,tuple):return [0] if b==d else []
    if len(b)==1:return uses(b[0],d+1)
    return uses(b[0],d)+[1+k for k in uses(b[1],d)]
def loop():
    x=c.D(P)
    for n in range(5):
        old=depth(x)
        assert x==c.D(c.seed(n))
        costs=[]
        for p in ('000','00','0'):
            fn,arg=at(x,p)
            counts=uses(fn[0])
            assert counts
            costs.append(max(counts))
            x=c.deposit.round_at(x,{p})
        assert x==c.D(c.seed(n+1))
        assert depth(x)>old and costs[-1]==1 and costs[1]>1
        print(n,'right depths',old,depth(x),'actual max use depths',costs,'body = a single passive frame by the grammar')
def naive():
    def wrap(n,v):
        for i in range(n):v=(I,v)
        return v
    for d in (2,4,8):
        fn=bind('y',wrap(d,'y')); arg=wrap(12,I)
        src=(bind('f',(bind('x',('f','x')),arg)),fn)
        assert uses(at(src,'00')[0][0])==[1]
        cut=c.deposit.round_at(src,{''})
        cut=c.deposit.round_at(cut,{'00'})
        assert uses(cut[0][0])==[d]
        out=c.deposit.round_at(cut,{''})
        direct=c.deposit.round_at(src,{'00'})
        direct=c.deposit.round_at(direct,{''})
        direct=c.deposit.round_at(direct,{''})
        assert direct==out and depth(out)-depth(cut)==d-1
        print('open shallow control at use 1, projected use',d,'gain in raw depth',d-1)
if __name__=='__main__':loop();naive()
