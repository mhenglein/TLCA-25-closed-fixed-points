"""One real reset square with deposited charges. Finite supplied front."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.resolve()))
from deposit import *
from itertools import product
def paths(w):
    for piece in w:
        if isinstance(piece,int):yield ('',piece)
        else:
            for a,x in paths(piece[1]):yield piece[0]+a,x
def nodes(t,p=''):
    w,u=t
    yield p,w
    if isinstance(u,tuple):
        for i,v in enumerate(u):yield from nodes(v,p+str(i))
def test():
    source=decorate(y(0))
    num=sub(source,arg+'10')[0][-1] # operator binder of original seed
    ax,_=act(source,0)
    au=sub(ax,old)
    bu=both(source,[arg])
    assert bare(au)==bare(bu)
    place=arg+'1'+edge*m+'0'
    wordA=sub(au,place)[0];wordB=sub(bu,place)[0]
    assert wordB==(num,)
    def check(v,seq):
        return num in v if not seq else any(check(e[1],seq[1:]) for e in v if isinstance(e,tuple) and e[0]==seq[0])
    pats=['ARRRRRAA','ARRARRAA']
    for w in product(pats,repeat=m):
        assert check(wordA,''.join(w))
    # With all sites, this one node enables a 16-step exact reset at phase 0.
    # Excluding the non-field C carrier from U leaves only short alpha paths.
    maxrest=max(len(a) for p,w in nodes(au) if not p.startswith(arg) for a,x in paths(w))
    assert maxrest<=8
    print('seed',num,'inner left at',place,'beta singleton',wordB)
    print('all 4 length-16 path checks PASS; outside C max alpha depth',maxrest)
    # Restrict the list to its permanent exterior. The two wrapper roles
    # are explicit in this finite supplied front.
    assert old.startswith('01') and guest.startswith('01')
    def live(v,drop):
        return [(p,w) for p,w in nodes(v) if p.startswith('01') and not p.startswith(old)
            and not (drop and p.startswith(guest))]
    def alphabet(items):return {x for _,w in items for s,x in paths(w)}
    raw=alphabet(live(ax,False));pruned=alphabet(live(ax,True))
    assert num in raw and num not in pruned
    # Actual transfer from V0 to V1 computed on both sides.
    v1,_=act(au,1)
    vv,_=act(bu,1)
    equal=both(ax,[old+arg,guest])
    assert vv==equal
    assert bare(v1)==bare(vv)==dest(2)
    height=lambda items:max(len(s) for _,w in items for s,_ in paths(w))
    for drop in (False,True):
        print('omit carrier',drop,'vertical heights V0, beta V1, alpha V1:',
              *(height(live(v,drop)) for v in (ax,vv,v1)))
        assert alphabet(live(vv,drop))<=alphabet(live(ax,drop))
if __name__=='__main__':test()
