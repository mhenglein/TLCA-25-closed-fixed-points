"""Diagnostic only. A pass has no sufficiency meaning. No search for minimizers."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent.resolve()))
from certify import PATS,enc,paths,supported
from itertools import product
A,B=PATS
pure={(s+s)[j:j+9] for s in PATS for j in range(8)}
mixed={(s+t)[3:12] for s,t in [(A,B),(B,A)]}
def classify(alpha,beta,start):
    available,sites=supported(alpha,beta,start)
    hits={}
    for z in sites:
        deny={w[0] for w,_ in paths(beta[z]) if w}
        for w,x in paths(alpha[z]):
            assert len(w)<=9
            if len(w)==9 and w[0] not in deny:
                hits.setdefault(w,set()).add(z)
    return pure-hits.keys(),bool(mixed&hits.keys())

def test():
    # Compare windows directly with periodic offsets and all possible two-block joins.
    universe={(s+t)[j:j+9] for s,t in product(PATS,repeat=2) for j in range(8)}
    assert len(pure)==16 and len(mixed)==2 and len(universe)==18 and universe==pure|mixed
    assert {(A+B+A)[j:j+9] for j in [3,11]}==mixed
    print('pure',sorted(pure),'mixed',sorted(mixed))
    # Enumerate transitions for every possible phase, all response lengths up to 60.
    hits=0; tests=0
    for d,a,b,s in product(range(10,26),range(10),range(61),range(8)):
        end=d-a+b
        k=((s+1)-d)%8
        k1=((s+1)-end)%8
        hit=(a==9 and b==0 and (end-1)%8==s)
        assert d + k <= end + k1 + 8 + 8*hit
        assert (d+k>end+k1+8)==hit
        hits+=hit;tests+=1
    print('local alignments',tests,'upcrossings',hits)
    # A dummy adversary can implement any of the windows at a single site.
    def word(strings):return sum((enc(w,7) for w in sorted(strings)),())
    for missing in pure:
        assert classify({0:word(universe-{missing})},{0:(7,)},{7})==({missing},True)
    assert classify({0:word(pure)},{0:(7,)},{7})==(set(),False)
    for m in mixed:
        assert classify({0:word(pure|{m})},{0:(7,)},{7})==(set(),True)
    assert classify({0:word(universe)},{0:word(['A','R'])},{7})==(pure,False)
    assert classify({0:word(universe)},{0:(1,)},{7})==(pure,False)
    print('21 synthetic tests PASS')
if __name__=='__main__':test()
