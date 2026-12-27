"""Direct controls, Python 3.12. This is not a lambda model.
Check each slot of the installed two-colour identity in a finite
noncommutative monoid with extra inputs outside the retract. Also
check the normalization of one ordering of each length through nine rows, invariant under relabelling.
"""
from itertools import product

e, z, t = '', '#', '?'
D = [e, z, 'a', 'b', 'aa', 'ab', 'ba', 'bb', t, '*']

def rho(x):
    return {'?':'a','*':'b'}.get(x,x)

def p(x,y):
    w=rho(x)+rho(y)
    return z if len(w)>2 or z in w else w

def decode(i,j,k,w):
    # Return all forced values. At the intersection the two readings
    # must agree. L and R have their true diagonal but arbitrary off it.
    assert len(w)==14
    s, l, r=w[:4], w[4:9], w[9:]
    out=[]
    if r==(i,j,j,k,k) and s==(l[0],l[2],l[3],l[4]):
        a,x,b,y,c=l
        out.append(L(p(a,b),p(x,y),c))
    if l==(i,i,j,j,k) and s==(r[0],r[1],r[2],r[4]):
        a,b,y,d,c=r
        out.append(R(a,p(b,d),p(y,c)))
    assert out and len(set(out))==1, (i,j,k,w,out)
    return out[0]

def L(a,b,c):
    return p(a,c) if a==b else ('left',a,b,c)

def R(a,b,c):
    return p(a,b) if b==c else ('right',a,b,c)

def check():
    count=0
    assert p('a','b')!=p('b','a')
    for i,j,k in product(D,repeat=3):
        assert p(p(i,j),k)==p(i,p(j,k))
        assert decode(i,j,k,(i,j,j,k,i,i,j,j,k,i,j,j,k,k))==p(p(i,j),k)
        count+=1
    for s in D:
        def P(u,v,w): return decode(s,s,s,(e,e,e,e,v,w,v,v,v,u,u,u,u,u))
        def Q(u,v,w): return decode(s,s,s,(u,u,z,u,u,u,u,v,u,s,s,w,w,s))
        assert P(e,s,s)==e and P(s,e,z)==Q(e,z,s)==L(e,z,e) and Q(s,s,z)==z
        count+=4
        for b in D:
            def low(a,w,c,d):return decode(s,s,s,(e,e,b,e,a,a,a,w,a,c,c,d,d,c))
            b=rho(b)
            assert P(s,e,b)==low(e,b,s,s)==L(e,b,e) and low(s,s,e,b)==b
            count+=3
        for x,y in product(D[:8],repeat=2):
            def U(a,b,c):return decode(s,e,e,(x,e,e,e,a,b,e,e,e,c,e,e,e,e))
            def V(a,b,c,d):return decode(e,s,e,(e,x,y,e,e,e,a,b,e,e,c,d,e,e))
            def W(a,b,c):return decode(e,e,s,(e,e,e,y,e,e,e,e,a,e,e,e,b,c))
            assert U(s,s,x)==x and W(y,s,s)==y
            assert U(x,y,s)==V(x,y,s,s)==L(x,y,e)
            assert V(s,s,x,y)==W(s,x,y)==R(e,x,y)
            count+=6
    print(count,'two-colour decodes')
    for n in range(1,10):
        row=[(j,i) for i in range(n) for j in range(3)]
        swaps=0
        while True:
            for a,(l,r) in enumerate(zip(row,row[1:])):
                if l[0]>r[0]:
                    assert l[1]!=r[1] and l[0]!=0 and r[0]!=2
                    row[a],row[a+1]=r,l
                    swaps+=1
                    break
            else:
                break
        assert row==[(j,i) for j in range(3) for i in range(n)]
        assert swaps==3*n*(n-1)//2
    print('all nine row counts. Sorting uses distinct rows only')
if __name__=='__main__':check()
