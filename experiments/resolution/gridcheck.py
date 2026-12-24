from math import factorial as f
from collections import Counter
import itertools
from fractions import Fraction
def direct(n,i):
    return Counter({j: 2**(j-i) for j in range(i,n)})
def expand(n,m,i):
    u=direct(n,i)
    w=Counter()
    for j in u:
        c=u[j]
        k=m*j
        for a in range(k,n*m):
            d=a-k
            w[a]+=c*(2**d- (2*2**(d-m) if d>=m else 0))
    return w
count=0
for k in range(1,6):
    n=f(k)
    for i in range(n+1):
        assert expand(n,k+1,i)==direct(n*(k+1),i*(k+1))
        count+=1
print(count,'coarse positions')
data=[*itertools.product(range(3),repeat=4)]
count=0
for m in (3,5,8):
    def exps(w):
        return [sum(c*2**(m*(i-j)) for j,c in enumerate(w[:i+1])) for i in range(len(w))]
    tables={w:exps(w) for w in data}
    for l,r in itertools.product(data,repeat=2):
        test=all(x<=y for x,y in zip(tables[l],tables[r]))
        assert (l<=r)==test
        count+=1
print(count,'word comparisons')
