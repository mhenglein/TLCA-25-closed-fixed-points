"""Finite payment-control. Trace *word suffixes*, not just counts.
Independent R scan by final top-level bracket. No installed table.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[4] / 'resolution'))
from padded_minimum import decorate, advance, bare, charge, positions, kind
from payments import P, B, D, I, M, field, head, at
from collections import Counter

def sub(t,p):
    for c in p:t=t[1][int(c)]
    return t
def extra(t,p,w):
    if not p:return (w+t[0],t[1])
    i=int(p[0]);f=list(t[1]);f[i]=extra(f[i],p[1:],w)
    return t[0],tuple(f)
def heavy(w,b):
    return [charge(x[1]) for x in w if isinstance(x,tuple) and x[0]=='R' and charge(x[1])>b]
def inert(t,k):return [z for r,z in positions(bare(t)) if z==k]
[old]=[p for p,v in positions(field(0,'hole')) if v=='hole']
def test(g,tail,early,alter):
    t=decorate(P)
    if alter:
        # Force confusing histories before and after the token.
        # These are synthetic inputs to the word law, not claims of reachability.
        pref=(('R', (('A',(61,)),2)),)
        t=extra(t,"10",pref*41)
        t=extra(t,"100010000010011101",pref*110)
        t=extra(t,"1",pref*9)
    W=sub(t,'10')[0];b=charge(W)
    trace=[]
    for level in range(1,6):
        assert bare(t)==P and sub(t,'10')[0]==W
        l=sub(t,'0')[0]
        if level>1:
            assert charge(l)>max(b,trace[-1][0])
            assert sub(t,'00')[0]==W
        for k in range(1,11):
            a=head(bare(t))
            if k==2:assert at(bare(t),a)==(B,M)
            if k==7:assert sub(t,a)[0][-len(W):]==W
            if k==8:
                s=sub(t,a+'0')[0]
                assert any(s[i:i+len(W)]==W for i in range(len(s)))
            marks={a}
            if k==g:marks.update(a+'0'+p for p,v in positions(at(bare(t),a+'0')) if kind(v)=='a' and v[0]==I)
            if k==2 and tail:marks.add('1')
            if k==5 and early:
                [other]=[p for p,v in positions(bare(t)) if v==(M,M)]
                marks.add(other)
            t,_=advance(t,marks)
            if level>1:
                assert t[0][-len(W)-1:]==(('R',l),)+W
                assert heavy(t[0],b)[-1]==charge(l)
        child=sub(t,old)
        nl=sub(child,'0')[0]
        assert ('A',s) in nl and charge(nl)>charge(l) and charge(nl)>b
        trace.append((charge(l),charge(s),charge(nl)))
        t=child
    return b,trace

for alter in (0,1):
    ref=test(7,False,False,alter)
    print("alter",alter,"W charge, then (left,s,next left)",ref,flush=True)
    for g,t,e in ((8,0,1),(9,1,1),(10,1,0)):
        assert ref==test(g,t,e,alter)
print("8 traces, 5 openings each. PASS")
