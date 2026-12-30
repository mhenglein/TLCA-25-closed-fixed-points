"""Two tagged B B firings, vertical replay, then an extra duplication at J.
The old and guest occurrences have identical binder markers but different
physical host provenance. This finite control has no visible mismatch.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'20261227-0423'/'delay'))
import variant3 as c
from payments import B

assert c.m==2
def modify(t,p,bit):
    w,u=t
    if not p:return ((bit,)+w,u)
    i=int(p[0])
    return w,tuple(modify(v,p[1:],bit) if i==j else v for j,v in enumerate(u))
def openpair(t,locs,book):
    for a in range(2):
        ps=[loc+c.edge*a for loc in locs]
        for k,pos in enumerate(c.opening):
            if k==0:
                assert pos=={''}
                bs=[]
                for path in ps:
                    assert c.bare(c.sub(t,path))==(B,B)
                    t=modify(t,path+'0',-1-a)
                    bs.append(c.sub(t,path+'0')[0])
                assert len(set(bs))==1
                book.append(bs[0])
            t,paid=c.advance(t,{path+p for path in ps for p in pos})
            if k==0:
                assert all(paid[path]==book[a] for path in ps)
    return t
def dup(t):
    for q in ['00','0','']: t,_=c.advance(t,{q})
    return t
def tail(u): return u+'001'
def token(word,bit):return sum(isinstance(x,tuple) and x[0]=='R' and bit in x[1] for x in word)
def replace(t,p,T):
    if not p:return T
    w,u=t
    return w,tuple(replace(v,p[1:],T) if i==int(p[0]) else v for i,v in enumerate(u))

def run(n):
    x=c.decorate(c.y(0))
    upper=[]
    T=dup(openpair(x,[tail(c.arg)],upper))
    assert c.bare(T)==c.dest(1)
    U=c.sub(T,c.old)
    assert c.bare(U)==c.y(1)
    actual=c.decorate(c.bare(U))
    # Detect actual U contribution separately with a disjoint alphabet.
    keys=[c.sub(actual,tail(c.arg)+c.edge*a)[0][0] for a in range(2)]
    def shift(v):
        w,ch=v
        return (w[0]+10000000,),tuple(shift(a) for a in ch) if isinstance(ch,tuple) else ch
    fresh=replace(shift(c.decorate(c.bare(T))),c.old,actual)
    Y=x
    for _ in range(n):
        Y=c.both(Y,[c.arg])
        T=c.both(T,[c.old+c.arg,c.guest])
        fresh=c.both(fresh,[c.old+c.arg,c.guest])
    # J makes both copies before the selected openings. The three
    # common R supplies on this side cancel the final A supplies.
    J=dup(Y);lower=[]
    paths=[tail(c.old+c.arg)+c.edge*(n*2),tail(c.guest)+c.edge*(n*2)]
    after=openpair(J,paths,lower)
    assert upper==lower and T==after
    for a,key in enumerate(keys):
        left,right=[q+c.edge*a for q in paths]
        for path in (left,right):
            w=c.sub(after,path)[0]
            assert token(w,-1-a)==1 and token(w,-2+a)==0
        assert key in c.sub(fresh,left)[0]
        assert key not in c.sub(fresh,right)[0]
        assert token(c.sub(U,tail(c.arg)+c.edge*a)[0],-1-a)==1
    print('Y blocks',n,'J duplicates, full endpoint and operator words PASS; tagged roots 4, U direct 2, sibling rejected 2')
if __name__=='__main__':
    for n in (0,1,2):run(n)
