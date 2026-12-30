"""Finite payment-delivery test for the exact required paths through words."""
import sys
from pathlib import Path
src=Path(__file__).resolve().parents[4] / 'resolution'
sys.path.insert(0,str(src))
from payments import P,I,B,M,D,KEY,app,bind,head,at,positions,redexes,field,round_at
from walk_words import kind
from padded_minimum import decorate, advance, bare
def sub(t,p):
    for i in p:t=t[1][int(i)]
    return t
def paths(w):
    for q in w:
        if isinstance(q,int):yield ('',q)
        else:
            for s,l in paths(q[1]):yield q[0]+s,l
def inspect(guard,tail):
    [edge]=[s for s,z in positions(field(0,'hole')) if z=='hole']
    t=decorate(P)
    for k in range(3):
        root=sub(t,'0')[0]
        seq=[]
        for j in range(1,11):
            a=head(bare(t))
            sel={a}
            if j==guard:
                sel.update(a+'0'+s for s,z in positions(at(bare(t),a+'0')) if kind(z)=='a' and z[0]==I)
            if j==2 and tail:sel.add('1')
            t,w=advance(t,sel)
            seq.append(max(len(s) for s,x in paths(w[a])))
        assert bare(t)[0]==field(0,P)[0]
        t=sub(t,edge)
        l=sub(t,'0')[0]
        # Operator words in order; contents of newest bracket precede older ones.
        for marker in ('AARRRRRA','AARRARRA'):
            def has(v,r):
                if not r:return v==root
                return any(has(q[1],r[1:]) for q in v if isinstance(q,tuple) and q[0]==r[0])
            assert has(l,marker[::-1]),(marker,k)
        pv=list(paths(l))
        print(guard,int(tail),k+1,'depths',seq,'max',max(len(s) for s,_ in pv),
              'A',max(s.count('A') for s,_ in pv),'R',max(s.count('R') for s,_ in pv),flush=True)
for guard,tail in [(7,False),(8,True),(9,True),(10,False)]:inspect(guard,tail)
