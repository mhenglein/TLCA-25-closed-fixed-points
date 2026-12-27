"""One optimal shape per length by monotonicity of the bill vs unary prefix.
Bound all smaller bills by unary-p rank alone, no word enumeration."""
def R(n):return (n-1)*((4*n+1)**8-1)//2
def lower(n,p):return 2**(n+1)-1-2**(n-p)
def least(n,p,q):
    # At equal length shrink each tree to 000 in turn, pushing slack to the last variable.
    m=p+q
    extra=n-11-4*m
    assert extra>=0
    return lower(n,p)+(2**q-1)*2**(n-p-q-2)+2**(extra+1)-2
def offset():
    n=71
    proposed=R(n)*23-least(n,8,7)
    assert least(n,8,7)==int('1'+'1'*8+'0'+'1'*7+'0'+'000'*18,2)-1
    # In each n,p class the bill maximum comes at q=m-p.
    # Dropping q by at least 1 allows bounding the rank by the unary p prefix.
    for n in range(11,97):
        m=(n-11)//4
        for p in range(min(m,8)+1):
            q=m-p
            assert R(n)*(p+m)-least(n,p,q)<=proposed
            assert R(n)*(p+m-1)-lower(n,p)<proposed
    # n>=97: R(n)*(2p+q) < 5^8*n^10 by 2p+q <= 2n.
    assert 5**8*97**10 < 2**97-1 and 98**10<2*97**10
    return proposed
if __name__=='__main__':
    gap=offset()
    print('n=71 p=8 q=7 minimum rank',least(71,8,7),'charge',23*R(71),'offset',gap)
    assert gap>0
    for alleged in [0,gap-1,gap+1]:
        assert alleged!=offset()
        print('REJECT alleged offset',alleged)
