# Checks for the fixed list • 26 December 2026

[Argument](2026-12-26.md) · [Literal constructor](../../../../experiments/dec27/swarm/LB/candidate-v2.md) · local evidence only.

Python 3.12.5, deterministic, no random seed. In an isolated folder use the exact candidate-v2.md, save the bytes between its Python fences including the final newline as install_v2.py, and save the named code blocks below, also including final newlines. Write the expected SHA-256 followed by two spaces and candidate-v2.md to candidate-v2.sha256. Run these commands from that folder.

```sh
shasum -a 256 -c candidate-v2.sha256
python3.12 -B install_v2.py
python3.12 -B check_v2.py
python3.12 -B roots.py
python3.12 -B sizes.py
```

All passed. The expression evaluator has a 30 million tick limit. Machine ticks do not count β rounds. The only runs on both actual controllers test fillers at indices 0,1,7,17. Gate approvals in that script use a constant toy field, and the full decoder comparison uses small controllers. No approved record from the full B was executed. The first toy path fixture mistakenly supplied δ rather than I δ as its source and was rejected. With this fixed the v1 decoder comparison failed. To recreate that failure change outerJ back to j in the host expander and compare the decoder with the internal version, leaving the frozen files intact and checking the appropriate file hashes independently.

The initial all-node cache exceeded 850,000 entries before returning a root. The final root code streams both versions of each fragment with a bounded memo table. For each controller fragment the protecting j is eight binders outside t. Metadata for these streamed chunks uses normality by the G grammar and the indicated free head index, so the normality flags are conditional on that observation. Other nodes combine metadata structurally. Each output row gives a structural hash, number of free indices required, normality and expanded node count. The last line counts stored nodes only. sizes.py separately counts applications and nodes without constructing the guarded syntax. Neither routine decides β equality. A bounded miss is UNKNOWN.

The narrow Lean question was whether branching on a two-sided join at the program’s own computed cost forces the negative result and a later finite join. Via the two-slot stdin helper from the assignment, the matching compiled project ran LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin on the exact Lean block. Toolchain v4.33.1. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. No builds. PASS, assuming distinct outputs and the two branch behaviors. Budget.Rounds uses parallel steps and erase and count pass between rounds and Red. The test does not construct the diagonal, prove the printer correct or prove separation. No clean committed reproduction or full audit run.

## SHA-256 inputs
```text
7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c  notes/s26/lb/candidate-v2.md
ad1ed73b313234736c96b2500027f011c7485f5bf19717c73a5a87572a045736  install_v2.py
a25e8c223bc0a63f5f59097c5d7651aae5e70fdcfdebe1501493846aea7f975c  check_v2.py
f201517b9c592329ebeeb12623a7c8d009557a37c6537387cdccc2707c50da5f  sizes.py
2a0a4abf2fd5cca7ec1332b46c209551557d93d037ae8ef79441c51707372127  roots.py
0107822cee9c5e79406e0efb63f641dd60fcd4feb048d2aabd3d96fc0346c74f  private-test.lean
5dd6f4bbe4ba102aae63e49152a19d4776608077fe38c7b25740e4dc4d9bf886  notes/resolution/heights.md
cbd6388fc1398c3cf3ba5d1ee2867dc064ff227270d8e57bb450217d084f9e33  notes/resolution/padded-minimum.md
613821bf7b9a69c380c522dd4651761b224fb786319539d2f3f451084eb47250  notes/resolution/minimum-test.md
2fcb964b427fbabac48e33e365dac4a2ac2d7f7e4e748d1f5c17468695055f84  notes/resolution/retained-key.md
d375a42079b65ba5ef136d29f0794b753a54d1e2b6f6e7f6588ec0d46344a030  reviews/heights.md
6620f7eaa190b4b281adfc86fa2f8d12c6c14f7d6d1648527ed95779c229b7bd  research/claims/C027.md
54767652de8932e37b28e34a1646ff5370267550b82cd3d0df89358eedad3bfc  formal/FrontierResearch/Directed/Budget.lean
51a5ba0c77450ca45cba0287041c9de2685a3520e12013fc314cbebf768feb7c  formal/FrontierResearch/Spectrum.lean
```

## Outputs
```text
PASS shortlex, data quotation, translation, shell, marked paths, budget, open field and decoder. Machine ticks 1702811
PASS actual controller fillers, toy field gate, both approved packets, sextuple controls. Total ticks 1781172
K, V(c,x), half, P, Hrow (104944, 22257) (308486651, 62943707) (434673017, 188964676) (869346035, 377929353) (1177832701, 440873066)
K 1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 0 False 104944
H 0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf 0 False 21596
front 2f868d1c29e49375612888739b91137be9e64ef242a04a349d667181a3eda70a 0 False 4789512
back 55d109eac03d40814a06c7c8881808f37f9136ac9a536ec10ffaa713770367ee 0 False 4789512
half 25c02eef75e5e1a1583d7476992f6c3e023c4101be619d2ac5b231ddf57f9867 0 True 434673017
P 77754fa5881c664efe850678f2075b9745566fda4b4c91cc6762426678ce921a 0 False 869346035
Hrow 7592cf9bfae99e9a3bc2895042d4c4d31a1858d3461ff89584e1d55e9b518e5d 0 False 1177832701
b bd0aa2fa7fc700097919f2044f605eb8c4cf224ce70f72baceb8126cc4552253 0 False 2355665406
b(K) 3cc69ec37b71028a5ec9370dfcea4005dc67e409d0c5f1b6265b60cbe4d88beb 0 False 2356085177
F_K(P) 59a9699d9edf6cf7a84becf76cea4f6d2b0964790466ccb14ecfee29d5ad5918 0 False 2047388619
unique nodes including intermediates 104713
'FrontierResearch.LB.aliasGate' depends on axioms: [propext, Quot.sound]
```

## check_v2.py
```python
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
```

## sizes.py
```python
"""Count nodes and applications independently, without walking a guarded tree."""
import install_v2 as s
def counts(t):
    if isinstance(t,int): return 1,0
    return add((1,int(len(t)==2)),*(counts(a) for a in t))
def add(*args):return tuple(map(sum,zip(*args)))
def times(n,p):return tuple(n*x for x in p)
def fragment(t):
    n,a=counts(t)
    # A finite unary/binary tree has a+1 leaves. tr replaces each leaf
    # by x pi pi and adds two binders per original binary node.
    tn,ta=n+8*(a+1)+2*a, a+2*(a+1)
    return tn+10*ta,3*ta
def prot(p):return p[0]+2*p[1],3*p[1]
def main():
    k,u,w=s.controls()
    frame=counts(s.frame())
    v=add(frame,(-6,0),times(3,fragment(u)),times(3,fragment(w)))
    # old input as one variable. First key occurrence inside the packet.
    K=counts(k)
    vk=add(v,K,(-1,0))
    D=add((5+4+1+2*4,4+2),prot(K),prot(vk),(2,1))
    # lambda, five supplies, head x, M, x, D, I, x x
    b=add((1+5+1+4+1+2+3,6),D)
    p=add((1,1),times(2,b))
    h=add((2+3+9+1,3+3),v,p)
    print('K, V(c,x), half, P, Hrow',K,v,b,p,h)
    assert (b[0],p[0],h[0])==(434673017,869346035,1177832701)
if __name__=='__main__':main()
```

## roots.py
```python
"""Finite tree digests, with identical subterms internally shared. No beta rules."""
import hashlib
from functools import cache,lru_cache
import install_v2 as src
nodes=[]
@cache
def node(tag,*a):
    if len(nodes)>=850000: raise RuntimeError('UNKNOWN memory cap')
    if tag=='v':
        raw=tag+str(a[0])
        free=a[0]+1
        normal=True
        n=1
    else:
        raw=tag+''.join(nodes[i][2] for i in a)
        free=max(0,max(nodes[i][3] for i in a)-(tag=='l'))
        normal=all(nodes[i][4] for i in a) and (tag=='l' or nodes[a[0]][0]!='l')
        n=1+sum(nodes[i][5] for i in a)
    nodes.append((tag,a,hashlib.sha256(raw.encode('ascii')).hexdigest(),free,normal,n))
    return len(nodes)-1
def V(i):return node('v',i)
def L(x):return node('l',x)
def A(x,*ys):
    for y in ys:x=node('a',x,y)
    return x
def emit(n,x):
    print(n,*nodes[x][2:],flush=True)
def read(t):
    if isinstance(t,int): return V(t)
    return (L if len(t)==1 else A)(*map(read,t))
def readnamed(t):return read(src.db(t))
Id,Pi,Sg,Delta=map(readnamed,(src.I,src.pi,src.sg,src.delta))
@cache
def numeral(n):
    return Pi if n==0 else L(L(A(V(0),numeral(n-1))))
@cache
def quote(t):
    tag,a=nodes[t][:2]
    if tag=='v': body=A(V(2),numeral(a[0]))
    elif tag=='l': body=A(V(1),quote(a[0]))
    else: body=A(V(0),*map(quote,a))
    return L(L(L(body)))
def varsPlus(env,n): return tuple(j+n for j in env)
# Stream both the open fragment and its j-guarded copy. At either
# insertion point j has index t+8. No semantic sharing in reductions.
def leaf(n):return hashlib.sha256(('v'+str(n)).encode()).hexdigest(),1
def box0(m):return hashlib.sha256(('l'+m[0]).encode()).hexdigest(),m[1]+1
def join(m,n):return hashlib.sha256(('a'+m[0]+n[0]).encode()).hexdigest(),m[1]+n[1]+1
def two(m):return box0(box0(m))
pp=two(leaf(1))
special={}
def rawpart(t,td):
    def gpair(d,m,n):
        r=leaf(d)
        j=leaf(d+8)
        return (join(join(join(r,pp),two(m[0])),two(n[0])),
                join(join(j,join(join(j,join(join(j,r),pp)),two(m[1]))),two(n[1])))
    def step(t,d,env):return go(t,d,env[:nodes[t][3]])
    @lru_cache(120000)
    def go(t,d,env):
        tag,a=nodes[t][:2]
        if tag=='v':
            x=leaf(env[a[0]]+4)
            return gpair(d,gpair(d+2,(x,x),(pp,pp)),(pp,pp))
        if tag=='l':
            return tuple(map(box0,step(a[0],d+1,(0,)+varsPlus(env,1))))
        return gpair(d,step(a[0],d+2,varsPlus(env,2)),tuple(map(two,step(a[1],d+4,varsPlus(env,4)))))
    result=step(t,td,())
    go.cache_clear()
    idx=len(nodes)
    for k,(h,n) in enumerate(result): nodes.append(('a',(),h,td+1+8*k,True,n))
    special[idx]=idx+1
    return idx
def fieldList(u,w,c,x):
    @cache
    def fill(t,d):
        tag,a=nodes[t][:2]
        if tag=='v':
            n=a[0]
            if n<d:return t
            if n==d:return u
            if n==d+1:return w
            if n==d+2:return c if nodes[c][3]==0 else V(d+nodes[c][1][0])
            assert n==d+3
            if x==A(V(0),V(0)):return A(V(d),V(d))
            return x if nodes[x][3]==0 else V(d+nodes[x][1][0])
        if tag=='l':return L(fill(a[0],d+1))
        return A(fill(a[0],d),fill(a[1],d))
    return fill(read(src.frame()),0)
@cache
def protect(t,d):
    if t in special:
        assert nodes[t][3]+8==d+5
        return special[t]
    tag,a=nodes[t][:2]
    if tag=='v':
        return A(V(d+2),V(d+2)) if a[0]==d else t
    if tag=='l': return L(protect(a[0],d+1))
    return A(V(d+4),protect(a[0],d),protect(a[1],d))
def run(k,u,w):
    left,right=rawpart(u,11),rawpart(w,9)
    def field(c,x): return fieldList(left,right,c,x)
    v=field(k,V(0))
    d=L(L(L(L(L(A(V(4),Delta,Delta,protect(k,0),protect(v,0)))))))
    x=V(0)
    b=L(A(x,L(L(L(x))),x,d,Id,A(x,x)))
    p=A(b,b)
    def f(c,x):return A(Delta,Delta,c,field(c,x),p)
    r=L(f(V(1),A(x,x)))
    rk=L(f(k,A(x,x)))
    return b,p,L(L(f(V(1),x))),L(A(r,r)),A(rk,rk),f(k,p)
def test():
    tiny=(src.pi,src.parse('[x y.x (y x)]'),src.delta)
    k,u,w=tiny
    half=src.half(k,src.listterm(u,w,src.pair(k,'?old')))
    assert nodes[run(*map(readnamed,tiny))[0]][2:]==nodes[readnamed(half)][2:]
    for t in (src.pi,src.I,src.delta,*tiny):
        assert read(src.data(src.db(t)))==quote(readnamed(t))
def actual():
    test()
    h=read(src.kernel()); k=read(src.key())
    u=A(h,quote(h),quote(k),Pi)
    w=A(h,quote(h),quote(k),Sg)
    for n,t in zip(['K','H','front','back'],[k,h,u,w]):emit(n,t)
    for n,t in zip(['half','P','Hrow','b','b(K)','F_K(P)'],run(k,u,w)):
        emit(n,t)
        assert not nodes[t][3]
        assert nodes[t][4]==(n=='half')
    print('unique nodes including intermediates',len(nodes))
if __name__=='__main__':actual()
```

## private-test.lean
```lean
import FrontierResearch.Directed.Budget
namespace FrontierResearch.LB
open T Directed.Budget
def Hit (c K : Closed) (n : Nat) : Prop :=
  ∃ p q : Nat, p + q ≤ n ∧ ∃ t, Rounds p c t ∧ Rounds q K t

theorem aliasGate (c K other : Closed) (cost : Closed → Nat)
    (diff : ¬ Beta other K)
    (yes : Hit c K (cost c) → Beta c other)
    (no : ¬ Hit c K (cost c) → Red c K) :
    Red c K ∧ ¬ Hit c K (cost c) ∧ ∃ m, cost c < m ∧ Hit c K m := by
  have neg : ¬ Hit c K (cost c) := by
    intro hit
    have wrong := yes hit
    obtain ⟨p,q,_,_,hp,hq⟩ := hit
    exact diff (wrong.symm.trans
      ((erase hp).sound.trans (erase hq).sound.symm))
  obtain ⟨m,hm⟩ := count (no neg)
  refine ⟨no neg,neg,m,?_,m,0,by omega,K,hm,.done⟩
  exact Nat.lt_of_not_ge (fun h => neg ⟨m,0,by omega,K,hm,.done⟩)

#print axioms aliasGate
end FrontierResearch.LB
```
