"""Finite call-by-need checks on the sealed source, no cost conclusions."""
import install as i
import hashlib
from pathlib import Path
assert Path('candidate.md').read_bytes().split(b'```python\n')[1].split(b'```')[0]==Path('install.py').read_bytes()
assert hashlib.sha256(Path('candidate.md').read_bytes()).hexdigest()==Path('candidate.sha256').read_text().split()[0]
from install import ap,db,parse,num,data,lam,names
calls=0
class Thunk:
    __slots__='t','e','v'
    def __init__(self,t,e=()):
        self.t,self.e,self.v=t,e,None
    def force(self):
        global calls
        if self.v is not None: return self.v
        t,e=self.t,self.e
        stack=[]
        while True:
            calls+=1
            if calls>30000000: raise ValueError('UNKNOWN')
            if isinstance(t,int):
                t,e=e[t].force()
            elif len(t)==2:
                stack.append(Thunk(t[1],e));t=t[0]
            elif stack:
                t,e=t[0],(stack.pop(),)+e
            else:
                self.v=t,e
                self.t=self.e=None
                return self.v
def obs(y,arities):
    # handler j returns lambda with j+1 nested lambdas then its tag numeral.
    hs=[]
    for j,a in enumerate(arities):
        tag=str(j)
        for _ in range(a+1): tag=(tag,)
        hs.append(Thunk(tag))
    body=ap(len(hs),*reversed(range(len(hs))))
    t,e=Thunk(body,tuple(reversed(hs))+(y,)).force()
    assert len(t)==1 and isinstance(t[0],str)
    j=int(t[0]); return j,tuple(reversed(e[:arities[j]]))
def nat(y):
    n=0
    while True:
        j,s=obs(y,[0,1])
        if j==0:return n
        y=s[0]; n+=1
def tree(y):
    j,s=obs(y,[1,1,2])
    if j==0:return nat(s[0])
    return tuple(map(tree,s))
def run(src,*args,extra=None):
    k=i.compile_lam(i.base+i.main,src,{'frame':data(i.frame()),**(extra or {})})
    return Thunk(ap(k,*args))
def yes(y):return obs(y,[0,0])[0]==0
def bits(s):
    v=db(i.pi)
    for x in reversed(s):
        b=db(i.pi if x=='1' else i.sg)
        v=((ap(0,b,v),),)
    return v
def check():
    for k in range(16):
        w=run('[n.bits (loop n inc nil)]',num(k))
        s=''
        while True:
            j,x=obs(w,[0,2])
            if not j:break
            s+=str(int(yes(x[0])));w=x[1]
        assert s==bin(k+1)[3:]
    I=db(i.I); D=db(i.delta)
    for t in (I,D,db(i.pi),db(i.sg),(D,D),((I,D),I),db(parse('[x y.x (y x)]'))):
        assert tree(run('quote',data(t)))==data(t)
        assert tree(run('trans',data(t)))==db(i.tr(names(t)))
        assert yes(run('same',data(t),data(I)))==(t==I)
    # Check that the open head in shell is lifted under every box.
    for d in [9,11]:
        t=(I,db(i.pi))
        v=i.guard(i.tr(names(t)),ap('t',i.pi))
        expected=db(v,('x',)*d+('t',))
        assert tree(run('shell',num(d),data(db(i.tr(names(t))))))==expected
    wordI='01000'; wordD='0110000000'
    word='10'+'0'+wordI+'10'+wordI+wordD+'11'+wordI+wordD+wordD
    for s,ok in [(word,True),(word+'0',False),(word[:-1],False),(word.replace('11'+wordI,'10'+wordI),False)]:
        y=run('[w.unpack w [p q c x a b t.path a (strip x) (strip t)] F]',bits(s))
        assert yes(y)==ok,(s,ok)
    for k in range(4):
        t=I
        for _ in range(k): t=ap(t,I)
        for n in range(k+1):assert yes(run('meet',num(n),data(t),data(I)))==(n==k)
    assert not yes(run('meet',num(2),data(I),data(D)))
    for n in range(5): assert tree(run('qn',num(n)))==num(n)
    # Rebuild a literal list for tiny controllers. Each unknown hole is
    # filled by the object function at the correct (different) depth.
    v=i.listterm(i.I,i.delta,i.pair(i.pi,'old'))
    sp='[x.fill Z (shell (plus eight three) (trans id)) (shell (S eight) (trans dd)) proj x frame]'
    assert tree(run(sp,data(0)))==db(v,('old',))
    expected=db(i.half(i.pi,i.listterm(i.I,i.delta,i.pair(i.pi,'?old'))))
    out=run('half0 (decoder proj [c x.fill Z (shell (plus eight three) (trans id)) (shell (S eight) (trans dd)) c x frame])')
    assert tree(out)==expected
    print('PASS shortlex, data quotation, translation, shell, marked paths, budget, open field and decoder. Machine ticks',calls)
if __name__=='__main__':check()
