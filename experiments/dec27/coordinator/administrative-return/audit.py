"""Audit concrete beta steps against a closed normal half of shape
lambda r. r M r D I (r r). Uses the repository's de Bruijn machine and
witness paths. No enumeration assumptions, random input or optimization."""
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0,str(Path('experiments/resolution').resolve()))
import return_machine as R
n=R.nodes
def WH(x,cap=40):
    for _ in range(cap):
        if n[x][0] != 'a':
            return x
        p=()
        y=x
        while n[y][0]=='a' and not R.redex(y):
            y=n[y][1]
            p=p+(1,)
        if n[y][0]!='a':
            return x
        x=R.step(x,p)
    return None

def nonhalf(x):
    z=WH(x)
    if z is None or n[z][0] != 'l':
        return None
    b=n[z][1]
    if not R.uses(b):
        return "absent"
    b=WH(b)
    if b is None:
        return None
    if n[b][0]=='l':
        return "two"
    if not R.uses(b):
        return "absent"
    args=[]
    while n[b][0]=='a':
        args.append(n[b][2])
        b=n[b][1]
    if b != R.var(0):
        return None
    if len(args)!=5:
        return "arity"
    if not R.uses(args[0]):
        return "last"
    return None

def audit(x,path,z,name):
    counts=Counter()
    for ps in path:
        for p in ps:
            h=R.get(x,p)
            assert R.redex(h)
            a,b=n[h][1:]
            ans=nonhalf(a) or nonhalf(b)
            if not ans:
                raise AssertionError((name,p,h,a,b))
            counts[ans]+=1
        x=R.develop(x,ps)
    assert x==z
    return counts

def test(M,q,word):
    # The left path need only exist. Do not audit it as a protected path.
    L=R.witness(M.x0,M.join)
    assert R.follow(M.x0,L)==M.join
    x=R.app(M.G,M.x0)
    rho=R.witness(x,M.join)
    right=audit(x,rho,M.join,"advance")
    A=M.driver(q,word,R.receive)
    Y=R.app(A,A,M.x0)
    Z=R.receive(M.marker(q,word,()),R.app(A,A,R.app(M.G,M.x0)))
    _,initial=R.prefix(Y,lambda u:u==Z)
    driver=audit(Y,initial,Z,"read")
    print(len(M.states),len(M.alphabet),q,len(word),len(L),dict(sorted(right.items())),dict(sorted(driver.items())))
    return right+driver

def main():
    B=R.lam(lambda x:R.app(x,R.I,x,R.I,R.I,R.app(x,x)))
    assert not nonhalf(B)
    assert not nonhalf(R.app(R.I,B))
    assert nonhalf(R.pack(R.I,R.I,R.I,R.I,R.I))=='last'
    total=Counter()
    orig=R.Machine([(1,(1,(0,1)),(0,())),(0,(2,(1,0)),(1,(0,))),(2,(2,()),(2,()))])
    total+=test(orig,0,(0,1))
    total+=test(orig,1,(1,0,0))
    total+=test(R.Machine([(0,(0,(0,0))),(1,(1,()))]),0,(0,))
    for s,k in [(1,1),(2,3),(3,4),(5,4),(5,5),(6,2)]:
        rows=[((q+1)%s,)+tuple(((q+i+1)%s,tuple((i+2*l)%k for l in range((q+i)%5))) for i in range(k)) for q in range(s-1)]
        rows.append((s-1,)+tuple((s-1,()) for _ in range(k)))
        M=R.Machine(rows)
        total+=test(M,0,())
        total+=test(M,s-1,tuple(range(k)))
    print("classified",sum(total.values()),dict(sorted(total.items())))
if __name__=='__main__':main()
