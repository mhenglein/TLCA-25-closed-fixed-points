"""Private finite counterexample attempts, reusing the supplied syntax test.
A fixture consistency check only. The independent proof is in report.md."""
from runpy import run_path
import sys
fixture=run_path(sys.argv[1])
globals().update({k:t for k,t in fixture.items() if not k.startswith('_')})
N=L(a(v('d'),rho))
def restore(t):
    # Finish the ten supplies and exactly the I restorations visible there.
    s=hs(t,10)
    return step(s,{p for p in selects(s,red) if node(s,p+'0')==I})
def field(q,t):return a(omega,K,V(q),t)
dN=a(v('d'),N)
tail=a(N,N)
assert normal(N)
assert toB(fill(a(N,B),'d',I))==P
assert restore(tail)==field(a(dN,dN),tail)
# Distinct internal reductions of both copies before the root. One
# normalizes away a vacuous data operand. The other keeps its eraser.
def delay(b):
    return a(bind('u',b),v('e'))
S=L(rho,d=delay(D),i=delay(I))
def first(t,q):return next(occurs(t,q))
firstD=first(S,delay(D))
firstI=first(S,delay(I))
left=step(S,{firstD})
right=step(S,{firstI})
assert left!=right
mix=step(a(S,S),{'0'+firstD,'1'+firstI})
assert mix==a(left,right)
fired=step(mix,{''})
assert node(fired,'1')==a(right,right)
assert fired==step(a(S,S),{'','0'+firstD,'1'+firstI})
assert node(fired,'1')!=mix
print("distinct half reductions before firing and nested parallel selections retain two updated right copies")
# Weaken the specialization assumption from reaching P literally to beta equality.
dval=bind('u z',P)
r=a(v('d'),v('d'),a(G,X))
inst=fill(fill(r,'d',dval),'x',I)
assert hs(inst,2)==P
assert F(P)==unfold(P,P)
assert node(F(inst),'0')!=B
print("right-only falsifier retains the open tail; beta-only machine specialization reaches P inside the field")
