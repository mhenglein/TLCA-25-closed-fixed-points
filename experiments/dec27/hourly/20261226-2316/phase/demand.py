"""Is every sequence of the two proposed blocks present at one and the same letter?"""
import sys
sys.path.insert(0, __import__("os").getcwd())
from phase import paths,decorate,bare,head,get,advance,positions,at
from padded_minimum import B,P,D,candidate,path,field
from itertools import product
Z,Y="ARRRRRAA","ARRARRAA"
t=decorate(P)
u=get(t,"0")[0][-1]
where=""
for k in range(5):
    assert at(bare(t),where)==P
    actual={v for v,x in paths(get(t,where+"0")[0]) if x==u}
    demand={''.join(b) for b in product((Z,Y),repeat=k)}
    assert demand <= actual
    print(k,"blocks",len(demand),"required,",len(actual),"seen for origin",u,"max length",max(map(len,actual)))
    if k==4:break
    for _ in range(2):
        t,_=advance(t,{where+head(at(bare(t),where))})
    assert at(bare(t),where)==candidate(0)
    for i,marks in enumerate(path(candidate(0),B,D,P)):
        if i>=6:break
        t,_=advance(t,{where+p for p in marks})
    for _ in range(2):
        t,_=advance(t,{where+head(at(bare(t),where))})
    assert at(bare(t),where)==field(0,P)
    [slot]=[p for p,v in positions(field(0,"slot")) if v=="slot"]
    where+=slot
