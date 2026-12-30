"""One real empty-prefix child supply, closing every enclosing name by
a normal test half. Uses the pinned machine only, not audit.py."""
import return_machine as R
a,l,v=R.app,R.lam,R.var
n=R.nodes
M=l(lambda i,b,d:d)
# The proof in the report works for every closed normal D.
B=l(lambda r:a(r,M,r,R.I,R.I,a(r,r)))
def close_all(x):
    assert not R.scope(x)[1]
    while R.scope(x)[0]:
        x=R.sub(x,B)
    return x
def test(M):
    x=a(M.G,M.x0)
    rho=R.witness(x,M.join)
    hits=0
    for marks in rho:
        for p in marks:
            tag,op,arg=n[R.get(x,p)]
            if n[arg][0]!='a' or n[arg][1]!=a(M.J,M.J):
                continue
            body=n[op][1]
            if n[body][0]!='a' or n[body][2]!=v(0):continue
            g=n[body][1]
            if n[g][0]!='v' or n[g][1]<1:continue
            f=close_all(op)
            assert R.step(f,(1,))==B
            t=close_all(arg)
            node=R.step(R.step(t,(1,)),())
            assert n[node][0]=='l'
            b=n[node][1]
            fields=[]
            while n[b][0]=='a':
                fields.append(n[b][2])
                b=n[b][1]
            assert b==v(0) and len(fields)==5 and not R.uses(fields[0])
            assert R.uses(n[n[B][1]][2])
            # If the suffix term itself were the argument, closing it by
            # B would defeat protection. The actual argument is a Tree.
            assert R.step(a(f,B),(1,1))==a(B,B)
            hits+=1
        x=R.develop(x,marks)
    assert x==M.join and hits>0
    print('rho',len(rho),'empty prefix supplies with operator reducing to half',hits,
          'argument exposes independent five-field tuple')
test(R.Machine([(0,)+( (0,()),)*4,(1,)+( (1,()),)*4]))
