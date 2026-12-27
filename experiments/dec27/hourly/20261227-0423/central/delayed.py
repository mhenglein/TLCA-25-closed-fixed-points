"""Independent finite square and actual-site path test. No v2 materialization."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'delay'))
from variant3 import *
from certify import supported,check as full,enc,PATS
from useful import nodes
def test():
    source,ax,bx,hi=check(0)
    au=sub(ax,old); bu=sub(bx,'')
    assert bare(au)==bare(bu)
    alpha=dict(nodes(au));beta=dict(nodes(bu))
    z=arg+'001'+edge*m+'0'
    seed=arg+'0010'
    ident=sub(source,seed)[0][0]
    assert beta[z]==(ident,)
    allpaths=set(paths(alpha[z]))
    for w in product(PATS,repeat=m):
        assert (''.join(w),ident) in allpaths
    assert max(map(lambda p:len(p[0]),allpaths))==16
    outside={k for k in alpha if not k.startswith(arg)}
    height=max(len(p) for k in outside for p,x in paths(alpha[k]))
    assert height<=1
    print('seed',ident,'site',z,'beta',beta[z],'16-step paths at same seed',4,'outside height',height)
    # Fresh U state corresponds to y(1). The next step puts the very same
    # fresh integer into the old and printed occurrences, but inside D only.
    fresh=decorate(bare(au))
    ztag=sub(fresh,z)[0][0]
    anew,_=act(fresh,1)
    for r in [guest,old+arg]:
        assert (PATS[0]*2,ztag) in set(paths(sub(anew,r+'001'+edge*(m*2)+'0')[0]))
    hits=[k for k,v in nodes(anew) if ztag in {x for _,x in paths(v)}]
    assert hits and all(k.startswith(guest) or k.startswith(old+arg) for k in hits)
    print('next square copy addresses',len(hits),'all confined to D')
    # Removing a whole call's parameter is a semantic test, not a result of
    # the earlier closed-zero omission rule.
    beta0={k:beta[k] for k in outside};alpha0={k:alpha[k] for k in outside}
    allowed={x for v in beta.values() for _,x in paths(v)}
    a=full(alpha,beta,allowed,[PATS[0]],{})
    b=full(alpha0,beta0,allowed,[PATS[0]],{})
    assert not a[0] and b[0]
    print('full zero potential?',a,'after call omission?',b)
if __name__=='__main__':test()
