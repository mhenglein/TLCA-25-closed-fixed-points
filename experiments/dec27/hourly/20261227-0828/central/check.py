"""Finite check of the actual tr, Scott loop and consumer. All inputs are
closed de Bruijn syntax except distinguished unforced arguments. No full v2
install. Marks are presence bits at every node of the runtime tr(numeral)."""
import sys, hashlib
from pathlib import Path
src=Path(__file__).resolve().parents[3]/'swarm'/'LB'
sys.path.insert(0,str(src))
import install_v2 as h
from install_v2 import db,ap,compile_lam,parse,num,data,names
sys.setrecursionlimit(12000)
assert (src/'install_v2.py').read_bytes()==(src/'candidate-v2.md').read_bytes().split(b'```python\n')[1].split(b'```')[0]
assert hashlib.sha256((src/'candidate-v2.md').read_bytes()).hexdigest()=='7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c'
calls=0
class Closure:
    __slots__='t','env','b','result'
    def __init__(self,t,env=(),b=False):
        self.t,self.env,self.b,self.result=t,env,b,None
    def wh(self):
        global calls
        if self.result is not None:return self.result
        calls+=1
        if calls>10000000:raise RuntimeError('tick cap UNKNOWN')
        t,e,b=self.t,self.env,self.b
        if isinstance(t,Closure):
            c,tag,p=t.wh()
        elif isinstance(t,int):
            c,tag,p=e[t].wh()
        elif isinstance(t,str):
            if t.startswith('STOP'):raise ValueError('unexpected computed constant: '+t)
            c,tag,p=False,'v',int(t)
        elif len(t)==1:c,tag,p=False,'l',(t[0],e,b)
        else:
            assert len(t)==2
            fx=Closure(t[0],e,b).wh()
            xx=Closure(t[1],e,b)
            if fx[1]=='l':
                body,en,bc=fx[2]
                # Consume the operator's root flag. Retain the application's.
                c,tag,p=Closure(body,(xx,)+en,bc).wh()
            else:c,tag,p=False,'a',(fx,xx)
        self.result=(c or b,tag,p)
        self.t,self.env=None,None
        return self.result
def normal(y,d=0,path='',flags=None):
    if flags is None:flags=[]
    b,k,r=y.wh() if isinstance(y,Closure) else y
    if b:flags.append(path)
    if k=='v':return d-r-1
    if k=='l':
        body,en,bc=r
        return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
def tr(t):return db(h.tr(names(t)))
def box(t):return ((t,),)
I=db(h.I)
def code(t):
    def go(t,d):
        if isinstance(t,int):return t
        if len(t)==1:return ap(d,(go(t[0],d+1),))
        return ap(d+1,go(t[0],d),go(t[1],d))
    return ((go(t,0),),)
def build(text,defs=h.base+h.main):
    return tr(compile_lam(defs,text,{'frame':data(h.frame())}))
def test(m,t,flag='none'):
    marks=[]
    z=normal(Closure(m),flags=marks)
    if z!=t:raise AssertionError(('erasure',str(z)[:170],str(t)[:170]))
    if flag=='none':assert not marks,marks[:8]
    else:assert len(marks)==flag,(len(marks),flag,marks[:5])
    return marks
def N(j):return box(Closure(tr(num(j)),(),True))
def chain(i):
    t=I
    for _ in range(i): t=(I,t)
    return t
def loop():
    f='[i.loop (S i) [x.A id x] id]'
    g='[i.out (loop (S i) [x.A id x] id)]'
    raw=build(f);out=build(g)
    for i in [0,1,2,4,8,16]:
        target=chain(i+1)
        ms=test(ap(raw,N(i)),tr(data(target)),i+1)
        test(ap(out,N(i)),tr(code(target)))
        print('loop',i,'tree flags',len(ms),'after fold 0')
def send():
    # A toy [c x.I x] syntax producer gives a genuine one-step right script.
    # A literal marked application (I I) is accepted by the actual path routine.
    prefix='mi = P F (V Z)\nml = P F (L mi)\nrs = cons (P T (A ml ml)) nil\n'
    f='[c x.A id x]'
    for side in ['T','F']:
        for key in ['dd','id']:
            call='[i.out (send '+key+' '+f+' '+side+' i Z one nil rs id id id)]'
            fn=build(call,h.base+h.main+prefix)
            for i in [0,1,3]:
                left=chain(i+1)
                back=((I,(0,0)),)
                t=db(h.pair(h.I,names(left if side=='T' else (back,back)))) if key=='dd' else I
                test(ap(fn,N(i)),tr(code(t)))
            print('send',side,key,'3 exact consumed outputs, live=0')
def kernel():
    k=h.kernel()
    assert h.summary(k)[0]=='0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf'
    q=tr(k)
    for side in [db(h.pi),db(h.sg)]:
        prog=ap(q,box('STOP-h'),box('STOP-k'),box(tr(side)))
        for i in [0,1,7,17]:
            test(ap(prog,N(i)),tr(code(I)))
        print('literal kernel rejections',side,'two unforced constants, live=0')
if __name__=='__main__':
    loop();send();kernel()
    print('closure observations',calls)
