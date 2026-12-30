from pathlib import Path
"""Linear coefficients for every site of the finite filler P. Never execute a controller."""
import sys
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from padded_minimum import decorate, advance, bare, positions, kind
from payments import P, B, I, M, D, head, field, at

def grab(t,p):
    for c in p:t=t[1][int(c)]
    return t

def hist(w):
    for e in w:
        if isinstance(e,tuple):yield from hist(e[1])
        else:yield e

def vector(t,p):
    return Counter(hist(grab(t,p)[0]))

def diff(a,b):
    # Signed, with no silent truncation of negative entries.
    x=a.copy()
    x.subtract(b)
    return {i:k for i,k in x.items() if k}

def comb(h,k=4):
    return Counter({i:k*v for i,v in h.items()})

[path]=[p for p,v in positions(field(0,'hole')) if v=='hole']
[slot]=[p for p,v in positions(D) if v==(2,2)] if sum(v==(2,2) for _,v in positions(D))==1 else [None]
addresses=dict(enumerate(p for p,_ in positions(P)))

def open_one(t,guard,tail,early):
    assert bare(t)==P
    b0, b1=vector(t,'0'),vector(t,'1')
    bm=None
    for step in range(1,11):
        fire=head(bare(t))
        marks={fire}
        if step==2:
            assert at(bare(t),fire)==(B,M)
            bm=vector(t,fire+'0')
            assert bm==b0+b1+vector(decorate(P),'0000000') or sum(bm.values())>=sum((b0+b1).values())
        if step==guard:
            marks.update(fire+'0'+p for p,v in positions(at(bare(t),fire+'0')) if kind(v)=='a' and v[0]==I)
        if step==2 and tail:marks.add('1')
        if step==5 and early:
            # Work in the separate M M before it is discarded.
            sites=[p for p,v in positions(bare(t)) if v==(M,M)]
            assert len(sites)==1 and sites[0]!=fire
            marks.add(sites[0])
        t,_=advance(t,marks)
    child=grab(t,path)
    assert bare(child)==P
    return child,(b0,b1,bm)

def run(g,t,d):
    y=decorate(P)
    trace=[]
    for j in range(4):
        y,entry=open_one(y,g,t,d)
        trace.append(entry)
    offsets=[]
    for j in range(3):
        l,r,bm=trace[j]
        lp,rp,_=trace[j+1]
        a=diff(lp,comb(l+r))
        b=diff(rp,comb(l+r))
        assert all(v>=0 for v in [*a.values(),*b.values()])
        offsets.append((a,b))
        assert all(v>0 for v in diff(bm,l+r).values())
        assert len(diff(bm,l+r))==1
    assert offsets[1]==offsets[2]
    # The SAME two s sites in the original right B supply the differences.
    gaps=[diff(r,l) for l,r,_ in trace[1:]]
    assert gaps[0]==gaps[1]==gaps[2]
    gap={addresses[i]:v for i,v in gaps[0].items()}
    assert len(gap)==2 and sorted(gap.values())==[-1,1]
    left,right=sorted(gap)
    assert left.startswith('1') and left[:-1]==right[:-1] and gap[right]==1
    assert at(P,left[:-1])==(2,2)
    return trace,offsets,gap

ref=run(7,False,False)
for g in (7,8,9,10):
    for t in (False,True):
        for d in (False,True):assert run(g,t,d)==ref
trace,offsets,gap=ref
print('PASS: 16 traces, 4 levels each. Basis vectors cover',len(addresses),'independent input sites.')
print('Differences at',gap)
print('Initial mass and BM triples',[[sum(x.values()) for x in z] for z in trace])
print('All offsets, by position')
for j,(a,b) in enumerate(offsets[:2]):
    print(j,{addresses[k]:v for k,v in a.items()})
    print(j,{addresses[k]:v for k,v in b.items()})
# D2 alone sees the first B M and second B B, not the second waiting x.
hidden=[k for k in offsets[1][0] if not any(k in w for w in (*trace[0],trace[1][0],trace[1][1]))]
print('Previously invisible contribution',[(addresses[k],offsets[1][0][k]) for k in hidden])
assert hidden
