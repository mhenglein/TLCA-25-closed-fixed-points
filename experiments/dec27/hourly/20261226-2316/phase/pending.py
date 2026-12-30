"""Finite perturbations of the exact slot with terminal supplies concurrent."""
import sys
sys.path.insert(0, __import__("os").getcwd())
from phase import paths,decorate,bare,head,get,advance,positions,at
from padded_minimum import B,P,D,candidate,path,field
from itertools import product
Z,Y="ARRRRRAA","ARRARRAA"
for mode in ("A","R","ARR"):
    t=decorate(P)
    old=get(t,"0")[0]
    c=old[-1]
    for ch in reversed(mode):old=(888888,(ch,old),999999)
    t=t[0],((old,get(t,"0")[1]),get(t,"1"))
    for _ in range(2): t,_=advance(t,{head(bare(t))})
    assert bare(t)==candidate(0)
    where=""
    for k in range(1,5):
        for i,marks in enumerate(path(candidate(0),B,D,P)):
            if i==6:
                [addr]=[where+p for p in marks if at(bare(t),where+p)==P]
                actual={v for v,x in paths(get(t,addr+"0")[0]) if x==c}
                demand={''.join(b)+mode for b in product((Z,Y),repeat=k)}
                assert demand <= actual
                print(mode,k,len(demand),max(map(len,actual)))
                if k==4:break
            t,_=advance(t,{where+p for p in marks})
        if k<4:
            [slot]=[p for p,v in positions(field(0,"slot")) if v=="slot"]
            where+=slot
            assert at(bare(t),where)==candidate(0)
