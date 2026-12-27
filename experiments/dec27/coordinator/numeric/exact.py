"""Audit selected seek/cost states, including the first shortlex positive price.
Private S26-2040/C0-B. Run from here with no args. Does not install v2.
"""
from pathlib import Path
import sys,hashlib
D=Path(__file__).parent.resolve()
audit=(D.parent/'controller/probe-limit.py').read_bytes()
assert hashlib.sha256(audit).hexdigest()=='628298a8beaa1ebe9ba6f062d2a0d6b4b25de2e4bf5c2a88b51a30d7fc6f455c'
sys.argv=[sys.argv[0],str(D.parents[1]/'swarm/LB/candidate-v2.md')]
exec(audit.split(b'for j,s in enumerate')[0])
def box(x):
    a=Lazy(None)
    a.val=x
    return a
class Number:
    def __init__(self,n):assert type(n)==int and n>=0;self.n=n
    def __call__(self,z):
        return lambda s:z.force() if self.n==0 else s.force()(box(Number(self.n-1)))
def read(x):
    k=0
    while not isinstance(x,Number):
        v=x(box(None))(box(lambda a:a))
        if v is None:return k
        x=v.force()
        k+=1
    return x.n+k
def check_mach():
    n=0
    for i in range(6):
        assert read(call('divtwo',N(i)))==i//2
        n+=1
        for j in range(6):
            for op,res in [('plus',i+j),('mul',i*j),('sub',max(i-j,0))]:
                assert read(call(op,N(i),N(j)))==res
                n+=1
    return n
print('raw Scott checks',check_mach())
h=lets(H,g['base']+g['main'],['frame'])
def binop(f):
    return lambda x:lambda y:Number(f(read(x.force()),read(y.force())))
for name,op in [('plus',binop(int.__add__)),('mul',binop(int.__mul__)),
        ('sub',binop(lambda x,y:max(0,x-y))),('divtwo',lambda x:Number(read(x.force())//2))]:
    a=h[name]
    assert a.t is not None
    a.t=a.e=None
    a.val=op
print('compressed checks',check_mach())
z='000';ident='01'+z;w='00'+ident*3
def R(n):return (n-1)*(((4*n+1)**8-1)//2)
def price(n,p,q):return R(n)*(p+p+q) if p<=8 else 0
for n,p,q in [(1,0,1),(15,0,1),(17,0,0),(23,1,0),(71,8,7),(82,9,10),(120,8,1)]:
    assert read(call('charge',N(n)))==R(n)
    v=read(call('cost',N(n),N(p),N(q),*(['id']*5)))
    assert v==price(n,p,q)
    print('cost',n,p,q,'charge',R(n),'cost',v)
accept=g['db'](g['parse']('[p q c x a b t.[x y.x]]'))
def seek(s,i,lo,f,yes,label,raw=False):
    a=N if raw else Number
    test(label,'seek',(a(i),a(f),bits(s[::-1]),a(lo),accept,'F'),T if yes else F)
seek(w,0,0,0,True,'failed artificial test, arithmetic compressed',True)
# Shape charges precede well-scoping. At n=15 the shortest p+q=1
# prefix 010 is followed by 4 shortest trees; earlier ones have bill 0.
v='010'+z*4
rank=lambda s:int('1'+s,2)-1
j=R(15)
lo=rank(v)
assert lo==40959 and j>lo
assert read(call('amount',bits(v)))==j
assert read(call('amount',bits(w)))==0
seek(v,j,lo,j-lo,True,'first positive price, parser callback')
seek(v,j-1,lo,j-1-lo,False,'gap below first positive price')
seek(v,j+1,lo,0,False,'no fuel at previous rank')
seek(v,j+1,lo,1,False,'next rank malformed')
b='100'+ident*4
assert len(b)==23
assert read(call('amount',bits(b)))==2*R(23)
seek(b,2*R(23),0,0,True,'positive price, closed shape')
seek(b,2*R(23)-1,0,0,False,'gap below closed shape')
seek(w,j+1,j+1,0,True,'floor above zero at closed shape')
seek(w,j,j+1,0,False,'floor forces gap')
print('PASS selected states. Callback only checks parsing, no approval or coverage.')
