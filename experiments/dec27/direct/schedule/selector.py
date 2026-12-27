from pathlib import Path
"""Private test of a selector suffix in the finite reference template."""
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[3].parent / 'experiments/resolution'))
from padded_minimum import advance, bare, decorate, charge, positions, kind
from payments import head, field, at, I, M, P, B

def node(t, path):
    for c in path:
        t=t[1][int(c)]
    return t
def mass(w):return sum(mass(x[1]) if isinstance(x,tuple) else 1 for x in w)
def test(guards,tail,n):
    # Preload the marked selector with varying numbers of nonempty prefixes.
    mr='1'+'0'+'0000'+'1'
    assert at(P,mr)==M
    def change(t,p,x):
        if not p:return x
        k=int(p[0])
        return tuple(v if i!=k else change(v,p[1:],x) for i,v in enumerate(t))
    x=M
    for _ in range(n):x=(I,x)
    t=decorate(change(P,mr,x))
    for _ in range(n):t,_=advance(t,{mr})
    assert bare(t)==P
    mu=node(t,mr)[0]
    assert 2*charge(mu)+1==mass(mu)
    old=''
    selected=[]
    for level in range(2):
        assert at(bare(t),old)==P
        assert node(t,old+mr)[0]==mu
        for step in range(1,11):
            a=at(bare(t),old)
            fire=old+head(a)
            if step==3:
                assert at(bare(t),fire+'0')==M
            marks={fire}
            if step==guards:
                marks.update(fire+'0'+r for r,u in positions(at(bare(t),fire+'0')) if kind(u)=='a' and u[0]==I)
            if step==2 and tail:marks.add(old+'1')
            t,paid=advance(t,marks)
            if step==3:
                word=paid[fire]
                selected.append(mass(word))
                if level==0:assert word[-len(mu):]!=mu
                else:assert word[-len(mu):]==mu
        intended=field(0,'target')
        [where]=[r for r,v in positions(intended) if v=='target']
        old+=where
        assert at(bare(t),old)==P and node(t,old+mr)[0]==mu
    return (mass(mu),*selected)
for g in [7,8,9,10]:
    for t in [False,True]:
        print(g,t,[test(g,t,n) for n in (0,1,7)])
