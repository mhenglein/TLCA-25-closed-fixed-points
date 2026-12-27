"""Small algebra tests of shortcuts only. No claim of a lambda realization."""
from itertools import product
e,z,h='e','z','h'
S=(e,z,h)
def r(x):return e if x==e else z
def p(x,y):return e if x==y==e else z
def L(x,y,c):return h if (x,y,c)==(e,z,e) else p(x,c)
def R(a,x,y):return e if (a,x,y)==(e,h,e) else p(a,x)

for a,b,c in product(S,repeat=3):
    assert p(p(a,b),c)==p(a,p(b,c))
    assert p(a,b)==p(r(a),r(b))
    assert p(a,e)==r(a)==p(e,a)
    assert L(a,a,c)==p(a,c)==R(a,c,c)
# Include both readings at every pin, extending by e on unspecified inputs.
total=0
for i,j,k in product(S,repeat=3):
    E={}
    def set_value(key,out):
        assert E.setdefault(key,out)==out
    for a,x,b,y,c in product(S,repeat=5):
        set_value((a,b,y,c, a,x,b,y,c, i,j,j,k,k),L(p(a,b),p(x,y),c))
        set_value((a,x,b,c, i,i,j,j,k, a,x,b,y,c),R(a,p(x,y),p(b,c)))
    assert len(E)==2*len(S)**5-1
    total+=len(E)
raw=L(e,z,e)
assert raw==h and r(raw)==z
assert r(p(R(e,r(raw),e),e))==z
assert r(p(R(e,raw,e),e))==e
print(total,'consistent E slots. At split R the projected input gives z, raw gives e.')
# Extra coordinate forgotten by the central projection. A positive integer
# length never reaches the absorber. Collapse infinity to a single element.
def mul(u,v):
    if u is None or v is None:return None
    return (u[0]+v[0],u[1]*v[1])
unit=(0,0)
def proj(x):return mul(unit,x)
A=[unit,None]+list(product(range(1,5),[0,1]))
for a,b,c in product(A,repeat=3):
    assert mul(mul(a,b),c)==mul(a,mul(b,c))
    assert mul(a,unit)==proj(a)==proj(proj(a))
m0=(1,1)
m=proj(m0)
assert mul(m0,m0)==(2,1) and mul(m,m)==(2,0)
print('general central projection: raw square differs from projected square')
# Bounded exponent audit. Threshold a may exceed the claimed period.
checks=0
for a in range(1,50):
    for b in range(a+1,60):
        d=b-a
        n=((a+d-1)//d)*d
        assert n>=a and n%d==0 and (2*n-a)%d==(n-a)%d
        checks+=1
print(checks,'positive-repeat thresholds')
