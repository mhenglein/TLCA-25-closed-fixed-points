"""Finite witness of 9 activations, exact fresh colors, two competing selector bodies,
and the preceding A R* tests. No execution of the installed controller."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from tagged import c,modify,token
from payments import B,M,D,I,app
from itertools import product

def test9():
    t=c.decorate(c.P)
    old=''
    kinds=['A','A','R','R','RA','R','R','A']
    # Select exactly the head on rounds 1 through 8, and restore the
    # pending guards on 7 as in the actual finite test. Then open the
    # old P and leave both discards alone in round 9.
    for i in range(9):
        if i<8:
            loc=c.head(c.bare(t))
            marked=c.opening[i]
        else:
            [loc]=[p for p,x in c.positions(c.bare(t)) if x==c.P and p!='1']
            marked={loc}
        w,u=c.sub(t,loc+'0')
        assert len(u)==1 and loc in marked
        if i:
            found=''.join(k for k in 'RA' if any(isinstance(v,tuple)
                  and v[0]==k and -i in v[1] for v in w))
            assert found==kinds[i-1],(i,found)
        if i==4:
            assert c.bare(c.sub(t,loc+'0'))==I
            assert c.bare(c.sub(t,loc+'1'))==D
        if i in (0,8):assert c.bare(c.sub(t,loc))==c.P
        t=modify(t,loc+'0',-1-i)
        t,paid=c.advance(t,marked)
        assert paid[loc]==(-1-i,)+w
        if i in (0,8):assert c.bare(c.sub(t,loc))==app(B,M,B,D,I,c.P)
    print('Nine selections. Next binder emissions',kinds,'last old P location',loc)
    assert token(t[0],-1)==token(c.sub(t,loc)[0],-9)==1
    assert token(t[0],-9)==0
    # A nonliteral fifth operator can become I via competing internal work.
    # On a written arm which postpones it, the two labels do not reach
    # the same binder until after another beta step.
    bad=c.bind('x',app(I,'x'))
    src=modify(c.decorate(app(bad,D)),'0',-7)
    w,_=c.advance(src,{''})
    def both(w):
        return all(any(isinstance(v,tuple) and v[0]==k and -7 in v[1] for v in w[0]) for k in 'RA')
    assert not both(w)
    w,_=c.advance(w,{''})
    assert both(w) and c.bare(w)==D
    ok,_=c.advance(src,{'','00'})
    assert both(ok) and c.bare(ok)==D
    print('Later-round false inference rejected. Selected inner work accepted.')
def phases():
    X,Y='ARRRRRAA','ARRARRAA'
    tables={X:[0,0,1,2,3,4,5,0],Y:[0,0,1,2,0,1,2,0]}
    count=0;seen=set()
    for m in range(1,9):
        for blocks in product((X,Y),repeat=m):
            w=''.join(blocks)
            for s in range(len(w)):
                pre=(w+w)[s:s+len(w)]
                k=len(pre)-1-pre.rindex('A')
                assert k==tables[blocks[s//8]][s%8]
                assert pre.endswith('A'+'R'*k)
                seen.add(((w+w)[s:s+9],k));count+=1
    pure={((w+w)[j:j+9],t[j]) for w,t in tables.items() for j in range(8)}
    mix=[{((v+w)[j:j+9],tables[v][j]) for v,w in [(X,Y),(Y,X)]} for j in range(8)]
    new=[m-pure for m in mix]
    assert [len(m) for m in new]==[0,0,0,2,2,2,2,0]
    assert len(pure)==16 and seen-pure==set.union(*new) and len(seen)==24
    print('Four extra disjoint mixed alternatives', [sorted(m) for m in new[3:7]])
    print('Periodic offsets',count,'lengths 1..8, arity/window pairs',sorted(seen))
if __name__=='__main__':test9();phases()
