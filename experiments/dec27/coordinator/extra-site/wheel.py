"""S26-2040/C0. Nine-round rotations. Local list and decoder from payments.
No quotation or certificate schedule is executed. Python 3.12 without -O.
"""
from chain import *
import sys
from itertools import accumulate
from hashlib import sha256
from heights import two
def G(y):
    return p.app(p.bind("fresh1 fresh2",p.field(0,y)[0]),p.D,p.I,p.P)
hole,=[r for r,z in p.positions(G("slot")) if z=="slot"]
Z=p.bind("r t",p.app("r","r",G("t")))
# The two leading binders let the last R supply be free even if the state is idle.
def C(y):
    return p.bind("w f",p.app(Z,Z,y))
def iterate(k,t):
    for _ in range(k):
        t=G(t)
    return t
def fields(k,t):
    for _ in range(k):
        t=F(t)
    return t
phases=[p.P]
for ix,rr in enumerate(ops[:8]):
    phases.append(p.round_at(phases[-1],rr))
assert phases[8]==G(p.P)
c=p.OMEGA
def F(y):return p.attach(c,y,p.P)
names=["d"+str(i) for i in range(8)]
rot=lambda a:[a[-1],*a[:-1]]
R=p.bind("r "+" ".join(names),F(p.app("r","r",*rot(names))))
def state(n):
    return p.app(R,R,*[C(iterate(n+(n+7-i)//8,phases[i])) for i in range(8)])
def slots(t):
    return {int(u[1:]):r for r,u in p.positions(t) if type(u)==str and u in names}
def unit():
    return p.app(R,R,*names)
def program(n):
    # Open skeleton. One contribution per still-identified state argument.
    y=unit()
    for t in range(9):
        r=p.head(y)
        sites=slots(y)
        assert sorted(sites)==list(range(8))
        nexts=[]
        for i in range(8):
            b=n+(n+7-i)//8+(i+t)//8
            inner=sites[i]+"001"+hole*b
            s=(i+t)%8
            nexts.append((inner,s,{inner+q for q in ops[s]}))
        red={r}.union(*(g for a,j,g in nexts))
        yield y,r,nexts,red
        y=p.contract(y,r)
    assert y==F(p.app(R,R,*rot(names)))
def insert_all(y,xs):
    if isinstance(y,tuple):
        return tuple(insert_all(x,xs) for x in y)
    return xs[names.index(y)] if y in names else y
def expect(n,y,t):
    return insert_all(y,[C(iterate(n+(n+7-i)//8+(i+t)//8,phases[(i+t)%8]))
                          for i in range(8)])
def shift_script(n):
    sites=slots(unit())
    # Shift distribution when crossing cyclically from n to n+1.
    for j in range(4):
        yield {r+"00"+("0" if j%2==0 else "")
               for i,r in sites.items() if j<2 or i==n%8}
def shift(x,n,pref=""):
    for g in shift_script(n):x=p.round_at(x,{pref+r for r in g})
    return x
def paper():
    # Entire original path as parallel reductions including nested selections.
    x=state(0)
    print("nodes",sum(1 for _ in p.positions(x)),"hole",hole)
    y=x
    for t,(tmp,r,sites,marks) in enumerate(program(0)):
        assert y==expect(0,tmp,t)
        op,arg=p.at(y,r)
        assert two(op) or two(arg)
        assert all(p.at(y,a)==phases[s] for a,s,_ in sites)
        y=p.round_at(y,marks)
        print("round",t+1,"selected",len(marks),"old",[(i,s) for i,(a,s,_) in enumerate(sites) if s==0])
    z=shift(F(x),0,OLD)
    assert y==z==F(state(1))
    # Direct second horizontal path. Compute both routes of the first square.
    y1=shift(x,0)
    assert y1==state(1)
    assert shift(y,1,OLD)==F(state(2))
    t=y1
    for _,_,_,marks in program(1):t=p.round_at(t,marks)
    assert t==F(state(2))
    # Negative. Wrong rotation of the vertical extra shift cannot meet.
    assert shift(y,0,OLD)!=t
    print("real 9/4 endpoint and square, wrong rotation separated")
def window(t0):
    # Give the genuine rotated source fresh labels. Compare its nine rounds
    # to the isolated activation inside the unique slot currently at P.
    pg=[*program(0),*program(1)]
    y=number(expect(0,pg[t0][0],t0))
    i=(-t0)%8
    loc,s,m=pg[t0][2][i]
    assert s==0
    v=at(y,loc)
    assert bare(v)==p.P
    spent=[]
    for j in range(9):
        b,t=divmod(t0+j,9)
        pref=OLD*b
        _,r,sites,gs=pg[t0+j]
        adr,s,marked=sites[(i+b)%8]
        assert s==j%8
        marks={pref+q for q in gs}
        root=pref+adr
        assert at(y,root)==v
        # sorted order as in advance
        seen={}
        for q in sorted(marks,key=lambda s:(len(s),s),reverse=True):
            y,seen[q]=step(y,q)
        v,ind=advance(v,ops[s])
        assert tuple(seen[pref+q] for q in sorted(marked))==ind
        spent.extend(ind)
        if j==7:v=at(v,hole)
    final=9+t0
    if final==18:want=F(F(state(2)))
    else:want=F(expect(1,pg[final][0],t0))
    assert bare(y)==want
    assert len(spent)==259 and mass(spent[0])==1 and mass(spent[-1])==33
    print("cut",t0,"argument",i,"operator histories",len(spent),mass(spent[0]),mass(spent[-1]))
if __name__=="__main__":
    paper()
    for t in range(9):
        window(t)
