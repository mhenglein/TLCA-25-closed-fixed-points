"""Finite call-by-need checks on the sealed source, no cost conclusions."""
import install_v2 as i
import hashlib
from pathlib import Path
assert Path('candidate-v2.md').read_bytes().split(b'```python\n')[1].split(b'```')[0]==Path('install_v2.py').read_bytes()
assert hashlib.sha256(Path('candidate-v2.md').read_bytes()).hexdigest()==Path('candidate-v2.sha256').read_text().split()[0]
from install_v2 import ap,db,parse,num,data,lam,names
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
    # Handler j takes a fields, then returns a lambda carrying its tag.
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

def apply_terms(y,*args):
    return Thunk(ap(len(args),*reversed(range(len(args)))),tuple(reversed(args))+(y,))
def read_code(y):
    def handler(tag,n):
        t=str(tag)
        for _ in range(n+1): t=(t,)
        return Thunk(t)
    def walk(v,d):
        t,e=v.force()
        tag=int(t[0])
        if tag==0:return walk(e[1],d),walk(e[0],d)
        if tag==1:return (walk(apply_terms(e[0],handler(d+2,0)),d+1),)
        return d+1-tag
    return walk(apply_terms(y,handler(0,2),handler(1,1)),0)
def more():
    global calls
    I=db(i.I); D=db(i.delta)
    k,u,w=i.controls()
    for side in [u,w]:
        for n in [0,1,7,17]:
            assert read_code(Thunk(ap(side,num(n))))==I
    codeI='01000'; codeD='0110000000'
    word='00'+codeI*3
    for side,ans in [('T',I),('F',((I,),(I,)))]:
        expected=db(i.pair(i.I,names(ans)))
        for key,result in [('id',I),('dd',expected)]:
            x=run('[w.unpack w (check '+key+' [c x.id] '+side+' Z) id]',bits(word))
            assert tree(x)==result
    for b,a in [(codeI*6,True),((codeI+codeD)*3,False)]:
        test=i.compile_lam(i.base+i.keydefs,'[w.many six w [xs v.key (erase xs)] id]',{})
        out=tree(Thunk(ap(test,bits(b))))
        assert out==((ap(0,*([I]*6)),) if a else I)
    print('PASS actual controller fillers, toy field gate, both approved packets, sextuple controls. Total ticks',calls)
if __name__=='__main__':more()
