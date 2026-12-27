"""Additional independent erasure targets. Never construct full v2."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import check as w
from check import h,db,ap,num,tr,Closure,normal,compile_lam,parse
from raw import inputTerm,target
def late():
    c=compile_lam(h.base,'[i.out (L (loop (S i) [x.A var x] var))]',{})
    prog=db(h.lam('t',h.raw(h.names(c))))
    succ=db(h.lam('t',h.pair(h.E,h.lam('e c',ap('c',h.pi,h.pi,h.box(ap('t',h.sg)))))))
    for n in (0,1,3):
        arg=inputTerm(n,True,True)
        for k in (0,1,2):
            flags=[]
            z=normal(Closure((prog,arg)),flags=flags)
            assert z==target(n+k+1)
            assert (len(flags)>0)==(k==0)
            print('input',n,'both marked, clean successors',k,'final marks',len(flags))
            arg=ap(succ,arg)
def atomcount(t):
    if isinstance(t,int): return 1
    return 1+sum(map(atomcount,t))
def framed(old):
    # Simultaneously replace the 4 free de Bruijn slots of the literal frame.
    # All replacements are closed.
    def go(t,d):
        if isinstance(t,int):
            if t<d: return t
            return [w.I,w.I,w.I,old][t-d]
        return tuple(go(x,d+(len(t)==1)) for x in t)
    return go(h.frame(),0)
def frames():
    call='(loop (S i) [x.fill Z id id id x frame] id)'
    expr=w.build('[i.'+call+']')
    out=w.build('[i.out '+call+']')
    direct=w.build('[i.'+call.replace('(S i)','i')+']')
    t=w.I
    for i in [0,1]:
        t=framed(t)
        print('observations before frame',i+1, w.calls)
        w.calls=0
        w.test(ap(expr,w.N(i)),tr(h.data(t)))
        print("clean S observations",w.calls)
        w.calls=0
        ms=w.test(ap(direct,w.N(i+1)),tr(h.data(t)),1)
        assert ms==['']
        print("marked successor observations",w.calls)
        w.calls=0
        w.test(ap(out,w.N(i)),tr(w.code(t)))
        print('frame number',i+1,'syntax size',atomcount(t),'one pre-fold root with marked outer successor, zero with clean S, clean fold')
def flags():
    for j in [0,1,2,7]:
        t=tr(num(j))
        flags=[]
        assert normal(Closure(t,(),True),flags=flags)==t
        assert atomcount(t)==len(flags)
        print('marked numeral',j,'sites',len(flags),'of',atomcount(t))
if __name__=='__main__':
    flags()
    late()
    frames()
    print('closure observations',w.calls)
