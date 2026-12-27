# Pure arithmetic on parse shapes. No interpreter.
def charge(n):
    return (n-1)*((4*n+1)**8-1)//2
best=(0,)
for n in range(11,128):
    for p in range(9):
        for q in range((n-11)//4-p+1):
            w='1'*p+'0'+'1'*q+'0'+'000'*(p+q+2)+'00'+'1'*(n-11-4*(p+q))+'0'
            assert len(w)==n
            rank=int('1'+w,2)-1
            floor=charge(n)*(2*p+q)
            best=max(best,(floor-rank,n,p,q,w,rank,floor))
print('excess, n, p, q, first word, rank, floor',best)
assert best[0]==30321527901930490590497
assert 5**8*128**10<2**127 and 129**10<2*128**10
# Independent maximization at the winning length using only minimum bits per term.
n=71
assert all(charge(m)*2*((m-11)//4) < 2**m + best[0] for m in range(11,65))
