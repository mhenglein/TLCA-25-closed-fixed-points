"""Independent ordered interpreter in repository. Finite control only."""
from chain import *
def normal(w):
    return tuple(i if a=='s' else (a,normal(i)) for a,i in nodes[w])
def read(t):
    return (normal(t[0]), tuple(map(read,t[1])) if isinstance(t[1],tuple) else t[1])
x=number(p.P)
y=ref.decorate(p.P)
assert read(x)==y
q=x
r=number(p.P)
other=(word([('s',-11)]),r[1])
alt=put(r,'1',(word([('s',-21)]),at(r,'1')[1]))
for i,rs in enumerate(ops):
    x,paid=advance(x,rs)
    y,bills=ref.advance(y,rs)
    assert read(x)==y
    assert tuple(map(normal,paid))==tuple(bills[j] for j in sorted(rs))
    other,same=advance(other,rs)
    alt,changed=advance(alt,rs)
    assert same==paid and other[1]==x[1] and other[0]!=x[0]
    assert tuple(map(mass,changed))==tuple(map(mass,paid))
    if i==1:
        assert changed!=paid
    print(i+1,len(rs),mass(paid[0]))
assert at(other,OLD)==at(x,OLD)!=at(alt,OLD)
# Equal counts and the same multiset of letters and brackets do not suffice.
v=at(x,OLD+'0')[0]
assert len(nodes[v])>=3
flip=word(nodes[v][::-1])
assert flip!=v and mass(flip)==mass(v)
print("PASS",mass(v),len(nodes[v]),len(nodes))
