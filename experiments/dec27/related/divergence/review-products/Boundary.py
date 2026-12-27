"""Small deterministic controls for the post-verdict examples. Python 3.12."""
import runpy
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
    prior=runpy.run_path(str(Path(__file__).with_name("Hostile.py")))
for key in ("app","subst","fn","I","K","K2","W","omega","pi","pair","step","head","spine"):
    globals()[key]=prior[key]
def wh(t,limit=120):
    for _ in range(limit):
        f,xs=spine(t)
        if isinstance(f,tuple) and xs:
            _,_,t=step(t)
        else:
            return t
    raise AssertionError("bounded weak head exhausted")
def payload():
    r=fn("n","x",pair(app("n",app("x",pi(0)),omega),I))
    rx=app(r,"n","x")
    moves,(left,tail)=head(app(rx,"h"),"h")
    assert all(k=="b" for k,_ in moves)
    moves,(s,)=head(left,"x")
    assert [(k,a) for k,a in moves if k=="n"]==[("n",2)] and s==pi(0)
    moves,(s,)=head(app(s,rx),"x")
    assert [(k,a) for k,a in moves if k=="n"]==[("n",2)] and s==pi(0)
    t=app(pi(0),subst(rx,n=omega))
    for _ in range(12):
        if spine(t)[0]==W: break
        _,_,t=step(t)
    assert t==app(omega,app("x",pi(0)),omega)
    print("payload-only read at arity two, zero head on passive projection")
def probe():
    x=app(K,K2)
    for i in range(7):
        z=fn("v",app(pi(i),"v","a","b"))
        for m in range(i,i+4):
            t=I
            for j in reversed(range(m)): t=pair(app(x,pi(j)),t)
            assert wh(app(z,t))==("a" if m==i else "b")
    print("28 two-way tests, short selects a and long selects b")
def separate():
    from itertools import product
    d=lambda z:fn("t",app(z,app("t","t"),I))
    xs=pair(app("x",pi(0)),I)
    # First activation M -> d(K) d(K) =β W W, second WW -> K.
    assert wh(app(K,app("t","t"),I))==app("t","t")
    assert wh(app(K,xs,I))==xs
    checked=0
    # Compare against a closed finite graph of weak head states through
    # either latent copy. Divergence is established here by a literal loop.
    for n in range(9):
        for choices in product((omega,K),repeat=n+2):
            t=app(d(choices[0]),d(choices[1]))
            for z in choices[2:]: t=app(z,t,I)
            t=app(t,xs,I)
            seen=set()
            for _ in range(80):
                if t in seen: break
                seen.add(t)
                h,args=spine(t)
                assert args and isinstance(h,tuple)
                _,_,t=step(t)
            assert t in seen
            checked+=1
    print(checked,"one-pass substitutions through shell depth eight, all enter literal loops")
if __name__=="__main__":
    payload()
    probe()
    separate()
