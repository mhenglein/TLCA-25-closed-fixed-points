"""Finite two-block controls. This does not build the v2 installer."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import *
import replay
def fixture():
    # A true U projection where e=2 is needed. The first x selection
    # creates the next binder, and B0 cancels that first round. U labels
    # from B0 have depth one. Mark both first and second lambda sites.
    # X=(λu.u) K I  where K=λz.z. A0 reduces left, then root.
    x=prepare(app(I,I,I))
    u=step(x,{'0'},{'0':1})
    A0=step(u,{''},{'':2})
    # only second marked call of A1 is still alive
    t=step(u,set(),{})
    binder=project(t,'0')
    assert [b[1] for b in binder[0]]==['R','A']
    assert step(t,{''},{'':2})==A0
    assert len(binder[0])==2 and all(not b[-1] for b in binder[0])
    # first round on a fresh instance, copy the redex rather than cancel it
    # through (λz.z z) ((λu.u) K). Both root copies get insertion prefixes.
    src=prepare((bind('z',('z','z')),(I,I)))
    lhs=step(step(src,{'1'},{'1':1}),{''},{'':2})
    rhs=step(src,{''},{'':2})
    for p in '01':
        assert project(rhs,p)[0] and project(rhs,p+'0')[0]==()
    checked=step(rhs,{'0','1'},{'0':1,'1':1})
    assert checked!=lhs and erase(checked)==erase(lhs)
    def norm(term):
        w,ch=term
        return through(w,lambda u: I if u==(I,I) else u), tuple(map(norm,ch)) if isinstance(ch,tuple) else ch
    assert norm(checked)==norm(lhs)
    print('cancellation e=2 leaves both first-round emissions, copy e=1 prefixes applications only')
def phases():
    replay.canonical=True
    t=prepare(P)
    ops=[]
    for j in range(3):
        for i,marks in enumerate(c.opening[:8]):
            address=head(erase(t))
            assert address in marks
            ops.append(project(t,address+'0')[0])
            t=step(t,marks,{address:8*j+i+1})
        [b]=[p for p,x in c.positions(erase(t)) if x==P and p!='1']
        t=project(t,b)
    ops.append(project(t,'0')[0])
    types=('A','A','R','R','RA','R','R','A')
    def require(tree,begin,end):
        for typ in types[(end-1)%8]:
            [entry]=[e for e in tree if e[0]==end and e[1]==typ]
            if end>begin:require(entry[-1],begin,end-1)
    for first in range(1,9):
        for length in (9,17):
            last=first+length-1
            require(ops[last],first,last)
            # Replace a real internal event with the same-looking event number
            # from a different field. The bare modal path survives, ancestry fails.
            def breakStamp(tree):
                return tuple((num+8 if num==first+4 else num,k,a,b,breakStamp(w))
                     for num,k,a,b,w in tree)
            bad=breakStamp(ops[last])
            try:require(bad,first,last)
            except ValueError:pass
            else:raise AssertionError
    print('all 8 phases carry nested 9 and 17 events with internal siblings, 16 wrong occurrence stamps rejected')
if __name__=='__main__':fixture();phases()
