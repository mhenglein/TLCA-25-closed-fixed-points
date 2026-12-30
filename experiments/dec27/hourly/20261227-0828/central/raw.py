"""Small live-input check on actual Raw guard, two projections, translation
and both handlers. Use an application chain headed by a bound variable so
that the expected final result itself is normal and has arbitrarily long paths.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import check as w
from check import h,db,ap,num,tr,Closure,normal,compile_lam,parse
def inputTerm(i,em,nm):
    return (ap(0,Closure(db(h.E),(),em),Closure(tr(num(i)),(),nm)),)
def target(n):
    r=0
    for _ in range(n):r=(0,r)
    return (r,)
def run():
    # var=V Z. Unfold f one more time than i.
    c=compile_lam(h.base,'[i.out (L (loop (S i) [x.A var x] var))]',{})
    prog=db(h.lam('t',h.raw(h.names(c))))
    for n in (0,1,3,7):
        for em,nm in ((False,False),(False,True),(True,False)):
            flags=[]
            z=normal(Closure((prog,inputTerm(n,em,nm))),flags=flags)
            assert z==target(n+1),(z,target(n+1))
            if not em:assert not flags,flags
            print('input',n,'E-marks',int(em),'numeral-marks',int(nm),'final marks',len(flags),'sample',flags[:3])
    print('closure observations',w.calls)
if __name__=='__main__':run()
