"""Direct controls, Python 3.12. All labelled tables through size three.
The tests use literal positive powers, tuples and the equations, without
the shell recursion or either algebraic simplification of Test.lean."""
from itertools import product, permutations

def check(n, table, count):
    D = range(n)
    def p(i, j): return table[i * n + j]
    if any(p(i,p(j,k)) != p(p(i,j),k) for i,j,k in product(D,repeat=3)):
        return
    count["assoc"] += 1
    def word(s):
        a, *r = s
        for b in r:
            a = p(a,b)
        return a
    ids = {x for x in D if p(x,x)==x}
    for r in range(3,10):
        actual = set()
        for x,y in product(D,repeat=2):
            a = word([x]*r + [y]*(r-2))
            b = word([x]*r + [y]*r)
            if (a,b) == (x,y):
                actual.add((x,y))
        assert actual == {(h,h) for h in ids}
        count["powers"] += 1
    if len(ids) != 2: return
    for e,z in permutations(ids):
        if any((p(a,e),p(e,a),p(a,z),p(z,a)) != (a,a,z,z) for a in D): continue
        count["two"] += 1
        # The observation H has a different carrier. Enumerate arbitrary H
        # and W without an assumption about the output W(H(z)).
        U=range(3)
        for H in product(U,repeat=n):
            for W in product(D,repeat=3):
                actual={(x,y) for x in U for y in D
                        if x==H[p(W[x],y)] and y==p(y,p(W[x],y))}
                w=W[H[e]]
                expected={(H[z],z)} | {(H[e],v) for v in D if p(w,v)==p(v,w)==e}
                assert actual==expected and len(actual) <= 2
                count["feedback"]+=1

for size in range(1,4):
    cnt=dict.fromkeys(["assoc","powers","two","feedback"],0)
    for t in product(range(size), repeat=size*size):
        check(size,t,cnt)
    print(size,cnt)

# Direct control for the torsion objection. In the two-element group
# both elements satisfy x^3=x, only the unit satisfies x^2=x.
assert [x for x in range(2) if 3*x%2==x] == [0,1]
assert [x for x in range(2) if 2*x%2==x] == [0]
print("PASS")
