"""Bounded falsification of the suffix and bit arithmetic, plus free-step controls."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[4] / 'resolution'))
from payments import P,I,B,field,at
from walk_words import kind,redexes
def qualifies(x):
    return x==I or (kind(x)=='l' and kind(x[0])=='l')
def free(t):
    return [p for p in redexes(t) if any(map(qualifies,at(t,p)))]
def opening():
    assert not qualifies(B)
    assert list(redexes(P))==['']
    assert list(redexes((P,I)))==['0']
    assert not free((P,I))
    assert '' in free((I,P))
    assert '' in free(((I,),P))
    print("P I has 1 legal redex, 0 free. Two positive controls.")
def counts():
    checked=crosses=both=0
    for p in range(9,27):
        cap=(p+7)//8
        for seq in product(range(cap+1),repeat=5):
            r=len(seq)
            t=sum(seq)
            if t<=r:continue
            for above in (0,1,2):
                l=r+above
                H=above+t
                for floor in range(r+1,H+1):
                    leftover=H-floor
                    pairs=[]
                    pos=above
                    for count in seq[:-1]:
                        new=list(range(pos+1,pos+1+count))
                        retained=[u for u in new if u>leftover]
                        if len(retained)>1:pairs.append(tuple(retained[-2:]))
                        pos+=count
                    need=floor-l+r-seq[-1]-(r-1)
                    assert need<=(cap-1)*len(pairs)
                    if p==9:assert all(b==a+1 for a,b in pairs)
                    for split in range(leftover+1,H+1):
                        crosses_here=sum(a<=split<b for a,b in pairs)
                        assert crosses_here<=1
                        left=sum(b<=split for a,b in pairs)
                        right=sum(a>split for a,b in pairs)
                        assert left+right+crosses_here==len(pairs)
                        crosses+=crosses_here
                        both+=int(left*right>0)
                        checked+=1
    print("tail and split",checked,"straddles",crosses,"pairs on both sides",both)
def gap():
    # Complete prefix tree of dummy headers, unique endpoint per header.
    # Enumerate every endpoint 10... including the two extremes for each length.
    # Compare every consecutive rank even across length boundaries.
    def rank(s):return (1<<len(s))-1+int(s,2)
    pref=['00','010','011','10','110','111']
    def inter(s):
        return rank(s),len(s)
    checked=0
    for regime in range(5):
        seq=[]
        for j,hdr in enumerate(pref):
            for k in range(11):
                val=[0,2**k-1,2**k//2,(13*j+7)%(2**k),(j**k)%(2**k)][regime]
                tok='10'+(format(val,'0%db'%k) if k else '')
                seq.append((rank(hdr+tok),k,hdr,len(tok)))
        seq.sort()
        for (u,a,pr,la),(v,b,qr,lb) in zip(seq,seq[1:]):
            assert v-u>2**a+2*2**b
            assert v-u>la and v-u>lb
            checked+=1
    print("ordered code block checks",checked,"synthetic headers only")
opening();counts();gap()
