"""Run the finite graph diagnostic on the three-supply D carrier."""
import sys
from pathlib import Path
sys.path[:0]=[
    str(Path(__file__).parent),
    str(Path(__file__).resolve().parents[4] / "dec27" / 'hourly/20261227-0324/central'),
    str(Path(__file__).resolve().parents[4] / 'resolution')]
import variant3, useful, certify
src,ax,bx,hi=variant3.check(0)
au=variant3.sub(ax,variant3.old)
bu=variant3.both(src,[variant3.arg])
alpha=dict(useful.nodes(au)); beta=dict(useful.nodes(bu))
initial={x for p,w in useful.nodes(ax)
         if p.startswith('01') and not p.startswith(variant3.old)
         for _,x in useful.paths(w)}
assert set(alpha)==set(beta)
for period in [(certify.PATS[0],),(certify.PATS[1],),
               (certify.PATS[0],certify.PATS[1]),
               (certify.PATS[1],certify.PATS[0])]:
    result=certify.check(alpha,beta,initial,period,{})
    print('period',period,'zero-potential certificate',result)
    assert result[0] is False

# Every marked D ancestor is either a lambda or contains the visible Z Z t
# application.  The latter has a lambda reduct after two supplies.  The P
# and H(P) subterms are retained under the merger premise because they are
# beta-equivalent to P.  This is a syntactic inventory, not a decision
# procedure for arbitrary lambda terms.
from walk_words import kind, redexes
from padded_minimum import bare
def closed(t,d=0):
    if isinstance(t,int): return t<d
    if kind(t)=='l': return closed(t[0],d+1)
    if kind(t)=='a': return closed(t[0],d) and closed(t[1],d)
    return True
p=variant3.arg+'001'+variant3.edge*variant3.m+'0'; term=bare(au)
rows=[]
for i in range(len(p)+1):
    u=term
    for bit in p[:i]:u=u[int(bit)]
    if closed(u): rows.append((i,p[:i],kind(u),len(redexes(u))))
print('closed ancestors',rows)
print('active path',p)
