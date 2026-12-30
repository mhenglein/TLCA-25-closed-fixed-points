"""Price-only tests including exact integer endpoints. No literal lambda search."""
from math import prod
from itertools import product
def case(s,q,a):
    p=len(s)
    n=5*sum(s)+5*a+4*(p+q)+11
    i=2**n-1
    G=prod(4*u+1 for u in s)
    H=G**2*(a+1)*2**(4*a+3*(p+q)+9)
    assert H*(2*p+q+1) <= i
    if p>8:
        d=(p-1)//8
        r=(8*(i-d)+1 + p-9)//(p-8)
        t=r+i+1-d
        assert r>8*H
        assert 8*t<=p*r+7 and 8*(t-1)>p*(r-1)+7
        return r.bit_length(), H.bit_length()
N=0
for p in range(13):
    for s in product(range(2),repeat=p):
        for q,a in product([0,1,7,23],[0,1,2,31]):
            case(s,q,a)
            N+=1
print('Exhaustive binary application counts with chosen endpoint and right budgets',N)
for p,q,a,S in [(0,0,0,0),(9,0,0,0),(9,50000,1,1),(50000,0,0,1),(9,0,50000,1),(10,1,0,50000)]:
    s=[S]+[0]*(p-1) if p else []
    print('p,q,last,first',p,q,a,S,'bits r,H',case(s,q,a))
