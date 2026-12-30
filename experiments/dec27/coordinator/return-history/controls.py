"""Direct finite walk over every kind of switch, and controls when a guard is dropped."""
from itertools import product

def test(N, M, start, rollout=6):
    C=start%4
    i=start%3
    # (family/earlier/trial with m/default, index, remaining fields)
    states={('g',0,0): i, ('b',0,0):i}
    states.update({('z',s,0):i for s in range(start)})
    states.update({('i',j,k):i for j,d in enumerate(N)
                   for k in range(d+2) if d<=start+k})
    nstep=0
    for t in range(rollout+1):
        nextstates={}
        n=start+t
        cap=M(n)
        limit=(1+n)*(cap+n+1)
        for (u,j,m),v in states.items():
            assert v <= i+t*(cap+C)
            if u=='g': w=C; source=('g',0,0)
            elif u=='b': w=0; source=('b',0,0)
            elif u=='z':
                assert j<n
                w=0; source=('z',j+1,0)
            elif m>0:
                assert N[j]<=n+m
                w=0; source=('i',j,m-1)
            else:
                assert N[j]<=n
                w=M(N[j]); source=('i',j,0)
            if t>=i+C: assert v+w<limit
            for y in [source,('b',0,0),('z',0,0),('z',1,0)]+[
               ('i',l,x+1) for l,x in enumerate(N)]:
                nstep+=1
                nextstates[y]=max(nextstates.get(y,0),v+w)
        states=nextstates
    return nstep

def main():
    checks=sum(test([0,k,j,35],M,s)
        for k,j,s,M in product([0,1,7,9],[0,2,8,13],range(1,7),
         [lambda n:0,lambda n:3*n,lambda n:2**(n*n)]))
    # No reset guard: starting at zero can put the right side at one too.
    assert not (1<0+1)
    # No initial remaining iterates: the observer at 1 can be given an
    # unsupplied trial of delay 35 for which the budget certainly fails.
    assert 2**(35*35) > (1+1)*(2**(1*1)+1+1)
    print(checks, "finite transitions, both failure controls pass")
if __name__=="__main__": main()
