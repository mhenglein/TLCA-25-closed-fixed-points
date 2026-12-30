# Candidate B • LB • 26 December 2026 • S26-2040
Version 2 supersedes the first host expansion. The host now uses outerJ for the decoder guard, fresh for Raw as required by the formulas and the internal de Bruijn compiler. No changes to the kernel, K, schedule, grammar, controller or reductions.

Immutable installation for B2, B3 and R4. One operator list. B1, sparse addresses, weighted delivery, primitive recursive description schedules and the low-index eight-round calibration are different installations. No separation or merger asserted. A complete constructor is included below, so symbolic tests may start. Use the actual index and actual syntax for any witness. Report a miss as UNKNOWN.

## Syntax
Finite pure λβ, α represented by de Bruijn indices from zero. Application associates left. Full capture-avoiding β under all binders. Parallel ⇒ recursively idles or contracts selected application nodes whose original operator is a λ, reducing selected descendants before substitution. No newly created redex fires that round. j is the minimum SUM of parallel path lengths to literal common syntax, infinity if none. Δ selects all initial redexes. No η, observation, timeout or sharing rule. All counted points have closed representatives.

I=λx.x, δ=λx.x x, Ω=δ δ, [c,x]=λh.h c x. Macros insert literally with fresh binders.
For two controllers U₀,W₀ use the following list, with a bound around the whole body.

    π=λx y.x     σ=λx y.y     box(v)=λa b.v    E₀=λf g.f π π (g π π)
    tr(x)=x π π    tr(λx.v)=λx.tr(v)    tr(v w)=tr(v) box(tr(w))
    G_j(x)=x    G_j(λx.v)=λx.G_j(v)    G_j(v w)=j box(G_j(v)) box(G_j(w))
    A_j=λf g.j f g     D₀=λf x.f π π box(x)
    Raw(C,t)=G_{t π}((λj.tr(C) box(t σ) box(A_j) box(D₀)) E₀)
    U(t)=Raw(U₀,t)    W(t)=Raw(W₀,t)
    0̄=π    succ(n)=λe c.c n     tᵢ=[E₀,tr(ī)]    S(t)=[E₀,λe c.c π π box(t σ)]
    f₀=λf g t y z.f f g t (a U(t)) ((f f g S(t) y (g f g S(t))) z)
    g₀=λf g t.(f f g S(t) (a W(t)) (g f g S(t))) (g f g t)
    List(o)=λa.f₀ f₀ g₀ t₀ (a o) (g₀ f₀ g₀ t₀)

G inserts its neutral head without translating that head. Controllers on Scott i reduce to λa b.Q(v), where Q(x)=x, Q(λx.m)=b (λx.Q(m)), Q(m n)=a Q(m) Q(n). Raw delivers literal v by the free path of heights §3. Only this privileged delivery uses the restriction on steps (operator or operand I or beginning with two λs). Ordinary comparisons are unrestricted. For the exterior grammar include T T : T with disjoint linear names.

## Exact choice of K and tester
Use an independent list instance L₀ with the controllers of key() below. At level i read the ith binary word in shortlex order including empty, 0 before 1. Parse exactly six unmarked closed terms by the grammar below. If a pair among positions (1,2), (3,4), (5,6) has identical syntax, front prints λh.h a b c d e f on this sextuple. Otherwise it prints I. Back always prints I. K=L₀(I). Tester E=λa b c d e f.L₀(λh.h a b c d e f), inserted with fresh names. This is a fixed specialized disjunction tester, sufficient in place of a universal tester. The live arguments are never quoted. An equal pair in β has a common spelling. The corresponding list link gives equality to K. In reverse trace the unique neutral wrapper of the live sextuple into a common reduct. In L₀(I) it cannot be the old I or a filler by head arity. The raw origin, after pending indices are filled, also delivers an accepted sextuple. Confluence and projection under the fresh h give the required equality. This uses the unfinished-list occurrence argument of heights §4.

## Operator and letters
Use List with the two controls of controls() below. Write V(c,x)=List([c,x]). Replace every application of m by j applied to both transformed children to get mʲ, preserving binders and variables. Treat the old x hole as an atom in the translation, then insert unguarded s s there.

    M=λi l d.d    D=λj r s t u.j δ δ Kʲ Vʲ(K,s s)
    B₀=λx.x M x D I (x x)    P=B₀ B₀
    F_c(x)=Ω c V(c,x) P      Hrow=λc x.F_c(x)
    R_c=λz.F_c(z z)          b(c)=R_c R_c       A=P    Y=b(K)

The terminal P is separate from the old operand. K means this literal term in the construction. Every closed c, including any spelling equivalent to K, can occur in a record. Replacing K inside the installation changes the program.

## Schedule and decisions
Use all binary words in the same shortlex order. Unary n is n ones then zero. A term has prefix 00 plus unary index, 01 plus body, 10 plus operator and operand, or 11 plus operator and operand for a selected application. Parse unary p, unary q, c, x, p source trees, q source trees, T with no suffix. Parse shape before validating. For complete parses with p≤8 use n = bit length and
R(n)=(n−1)((4n+1)^8−1)/2. Assign i=max(previous+1,R(n)(2p+q)), previous starts at −1. All other words get previous+1. Empty is malformed. Skip no words. Gaps reject. All parsed trees must be closed, c,x,T plain. Each source stripped of marks must literally be the current term and its marks must specify an allowed round. Require x ⇒ᵖ T ⇐ᑫ F_c(x), with literal equality also for zero rounds. The only other gate is j(c,K)>i+2p+q+1. Test by exhausting all joins through that sum. Failure to find a join within that finite set gives approval on a valid proof, never a proof of inequivalence. Nᵢ=i. Approved front prints [c,F_c^(i+1)(x)], back [c,b(c)]. Both print I on rejection. No depth, semantic fixed-set or runtime oracle.

## Literal implementation and scope
The embedded Python 3.12 source specifies finite syntax by structural recursion, independent of physical memory limits. Its install() describes K,P,Hrow,λc.b(c) in order. Do not materialize the huge expanded install() to run a small test. Use kernel(), key(), frame() or a shared tree. The λ source in strings uses [x y.body] for λx y.body, sequential literal let bindings (λname.rest) value and ! for fix. H=kernel() closes over a data representation of a four-hole list frame. The two controllers literally are H data(H) data(K) π and H data(H) data(K) σ. data is Scott tree syntax with Scott variable indices. The object program quote computes the syntax of data on that representation. No fixed-point search for the text. front/back rebuild the translated controller fragments using t indices 11 and 9 (nine binders added inside Raw, plus two extra in f₀). fill splices these open fragments directly and lifts the old child. protect inserts s s at the free old hole. The final fold produces Q under two binders. These are ordinary implementation arguments, subject to audit. Syntax is fixed by the code, including dead definitions. Stop and report any discrepancy with the mathematical description before drawing a conclusion.

Root digests use SHA-256 on ASCII v plus decimal index, l plus child hex digest, or a plus left and right hex digests. These reference trees and counts do not claim a complete execution.
    
    frame  e8f37e35888695fef05c444daabfe4f1044eb2d9c88acc9e35f3dde4b2825259  2057
    K      1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378  104944
    H      0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf  21596
    U₀     2f868d1c29e49375612888739b91137be9e64ef242a04a349d667181a3eda70a  4789512
    W₀     55d109eac03d40814a06c7c8881808f37f9136ac9a536ec10ffaa713770367ee  4789512

## Conditional finish
With Yfix=λf.(λx.f (x x)) (λx.f (x x)), q=Yfix (λr u z.E [u,z] [A,A] z Y z b(r u z)), Q=λu z.F_{q u z}(z). Off-key uniqueness forces every fixed z of Q u onto the key by the third test. On key the last two tests coincide. Either z=βY or u=βA and z=βA, and both alternatives suffice by the two unfoldings. If A≠βY then S(Q A)={A,Y} and S(Q Y)={Y} modulo β. No claim to exhaust F_K. The missing implication is separation. The p≤8 minimum exclusion is inherited conditional on the heights and padded-minimum arguments. Issue #150 at 779e9762f19ac47d5ebc4315a6453ad8c396325a.

## Constructor (SHA-256 ad1ed73b313234736c96b2500027f011c7485f5bf19717c73a5a87572a045736 including final newline)
```python
"""S26 LB. Python 3.12. Literal constructor. No term normalization during installation."""
import re,sys,hashlib
from functools import cache
sys.setrecursionlimit(100000)
def ap(x,*xs):
    for y in xs: x=(x,y)
    return x
def lam(ns,t):
    for n in reversed(ns.split()): t=(n,t,None)
    return t
def db(t,env=()):
    if isinstance(t,str): return env.index(t) if t in env else t
    if isinstance(t,int): return t
    if len(t)==3: return (db(t[1],(t[0],)+env),)
    return tuple(db(x,env) for x in t)
def parse(s):
    tok=iter(re.findall(r'[()\[\].]|[^\s()\[\].]+',s))
    def seq(end):
        args=[]
        for a in tok:
            if a==end: break
            if a=='[':
                ns=[]
                for b in tok:
                    if b=='.': break
                    ns.append(b)
                args.append(lam(' '.join(ns),seq(']')))
            elif a=='(': args.append(seq(')'))
            else:
                assert a not in '.)]',a
                args.append(a)
        else: assert end is None
        return ap(*args)
    return seq(None)
def compile_lam(defs,end,constants):
    body=parse(end)
    for line in reversed(defs.strip().splitlines()):
        if not line.strip(): continue
        lhs,rhs=line.split('=')
        n,*args=lhs.split()
        v=lam(' '.join(args),parse(rhs))
        if n.startswith('!'):
            n=n[1:]
            v=ap('fix',lam(n,v))
        body=ap(lam(n,body),v)
    for n,v in reversed(list(constants.items())): body=ap(lam(n,body),v)
    return db(body)
I=parse('[x.x]')
pi=parse('[x y.x]')
sg=parse('[x y.y]')
delta=parse('[x.x x]')
E=lam('f g',ap('f',pi,pi,ap('g',pi,pi)))
def box(x): return lam('_ _',x)
def pair(x,y): return lam('h',ap('h',x,y))
def tr(t):
    if t in ('?0','?1'): return t
    if isinstance(t,(str,int)): return ap(t,pi,pi)
    if len(t)==3: return lam(t[0],tr(t[1]))
    if len(t)==1: return (tr(t[0]),)
    return ap(tr(t[0]),box(tr(t[1])))
def guard(t,head,depth=0):
    if t in ('?0','?1'): return t+'@'+str(depth)
    if isinstance(t,(str,int)): return t
    if len(t)==3: return lam(t[0],guard(t[1],head,depth+1))
    if len(t)==1: return (guard(t[0],head,depth+1),)
    return ap(head,*(box(guard(u,head,depth+2)) for u in t))
# Insert named binders only into named subtrees, except for already closed
# db programs. Translate those programs back to names before adding boxes.
def names(t,env=()):
    if isinstance(t,int): return env[t]
    if len(t)==1:
        n='_'+str(len(env))
        return lam(n,names(t[0],(n,)+env))
    return tuple(names(u,env) for u in t)
def raw(C):
    a=parse('[f g.j f g]')
    d=lam('f x',ap('f',pi,pi,box('x')))
    return guard(ap(lam('j',ap(tr(C),box(ap('t',sg)),box(a),box(d))),E),ap('t',pi))
def listterm(U,W,old):
    t0=pair(E,tr(pi))
    s=pair(E,lam('e c',ap('c',pi,pi,box(ap('t',sg)))))
    child=ap('f','f','g',s,'y',ap('g','f','g',s))
    f=lam('f g t y z',ap('f','f','g','t',ap('a',raw(U)),ap(child,'z')))
    g=lam('f g t',ap('f','f','g',s,ap('a',raw(W)),ap('g','f','g',s),ap('g','f','g','t')))
    return lam('a',ap(f,f,g,t0,ap('a',old),ap(g,f,g,t0)))
def prot(t):
    if t=='?old': return ap('s','s')
    if isinstance(t,str): return t
    if len(t)==3: return lam(t[0],prot(t[1]))
    return ap('outerJ',prot(t[0]),prot(t[1]))
def half(k,v):
    d=lam('outerJ r s t u',ap('outerJ',delta,delta,prot(k),prot(v)))
    return lam('x',ap('x',parse('[i l d.d]'),'x',d,I,ap('x','x')))
@cache
def num(n):
    v=((1,),)
    for _ in range(n): v=(((0,v),),)
    return v
@cache
def data(t):
    if isinstance(t,int): v=ap(2,num(t))
    elif len(t)==1: v=ap(1,data(t[0]))
    else: v=ap(0,data(t[0]),data(t[1]))
    return (((v,),),)
base="""
fix f = [x.f (x x)] [x.f (x x)]
T x y = x
F x y = y
and x y = x y F
or x y = x T y
Z z s = z
S n z s = s n
P x y f = f x y
l x = x T
r x = x F
nil z c = z
cons a b z c = c a b
!plus a b = a b [n.S (plus n b)]
!mul a b = a Z [n.plus b (mul n b)]
pred n = n Z [k.k]
!sub a b = b a [n.pred (sub a n)]
zero n = n T [k.F]
le a b = zero (sub a b)
eq a b = and (le a b) (le b a)
!loop n f x = n x [k.f (loop k f x)]
!nth xs n = xs F [a b.n a [k.nth b k]]
V n v b a = v n
L x v b a = b x
A x y v b a = a x y
!same x y = x [n.y (eq n) [b.F] [b c.F]] [t.y [n.F] (same t) [b c.F]] [t u.y [n.F] [b.F] [b c.and (same t b) (same u c)]]
!lift x d = x [n.V ((le d n) (S n) n)] [b.L (lift b (S d))] [a b.A (lift a d) (lift b d)]
!put x d y = x [n.eq n d y (V ((le d n) (pred n) n))] [b.L (put b (S d) (lift y Z))] [a b.A (put a d y) (put b d y)]
!fold a b xs t = t (nth xs) [u.b [x.fold a b (cons x xs) u]] [u v.a (fold a b xs u) (fold a b xs v)]
out t a b = fold a b nil t
!inc w = w (cons F nil) [x xs.x (cons F (inc xs)) (cons T xs)]
!rev w acc = w acc [x xs.rev xs (cons x acc)]
bits w = rev w nil
!un w k bad = w bad [x xs.x (un xs [n.k (S n)] bad) (k Z xs)]
!tree w k bad = w bad [b u.u bad [c v.b (tree v [m a.tree a [n z.k (P c (A m n)) z] bad] bad) (c (tree v [m a.k (P F (L m)) a] bad) (un v [i a.k (P F (V i)) a] bad))]]
!many n w k bad = n (k nil w) [p.tree w [t u.many p u [ts v.k (cons t ts) v] bad] bad]
!plain t d = l t F (r t [i.le (S i) d] [u.plain u (S d)] [u v.and (plain u d) (plain v d)])
!strip t = r t V [u.L (strip u)] [u v.A (strip u) (strip v)]
!all f xs = xs T [a b.and (f a) (all f b)]
done w = w T [a b.F]
one = S Z
two = S one
three = S two
six = plus three three
var = V Z
id = L var
pack xs = L (A (A (A (A (A (A var (nth xs Z)) (nth xs one)) (nth xs two)) (nth xs three)) (nth xs (S three))) (nth xs (S (S three))))
!erase xs = xs nil [a b.cons (strip a) (erase b)]
"""
keydefs="""
match xs n = same (nth xs n) (nth xs (S n))
triple xs = or (match xs Z) (or (match xs two) (match xs (plus two two)))
key xs = triple xs (pack xs) id
kmain i = out (many six (bits (loop i inc nil)) [xs w.and (done w) (all [t.plain t Z] xs) (key (erase xs)) id] id)
"""
def key():
    u=compile_lam(base+keydefs,'kmain',{})
    w=compile_lam(base,'[i.out id]',{})
    return db(listterm(names(u),names(w),I))
main="""
!append xs ys = xs ys [a b.cons a (append b ys)]
!flat f xs = xs nil [a b.append (f a) (flat f b)]
single x = cons x nil
!any f xs = xs F [a b.or (f a) (any f b)]
abs t = t [i.F] [b.T] [a b.F]
fire t y = t [i.id] [b.put b Z y] [a b.id]
!par t = t [n.single (V n)] [b.flat [m.single (L m)] (par b)] [a b.flat [m.flat [n.cons (A m n) (abs a (single (fire m n)) nil)] (par b)] (par a)]
!meet n x y = or (same x y) (n F [k.or (any [u.meet k u y] (par x)) (any [u.meet k x u] (par y))])
!valid t d = r t [i.le (S i) d] [u.valid u (S d)] [u v.and (l t (abs (r u)) T) (and (valid u d) (valid v d))]
!act t = r t V [u.L (act u)] [u v.l t (fire (act u) (act v)) (A (act u) (act v))]
!path xs x t = xs (same x t) [a b.and (valid a Z) (and (same x (strip a)) (path b (act a) t))]
unpack w k bad = un w [p u.un u [q v.tree v [c w1.tree w1 [x w2.many p w2 [a w3.many q w3 [b w4.tree w4 [t z.done z (k p q c x a b t) bad] bad] bad] bad] bad] bad] bad] bad
!length w = w Z [a b.S (length b)]
four = S three
eight = plus four four
square n = mul n n
!divtwo n = n Z [k.k Z [j.S (divtwo j)]]
charge n = mul (pred n) (divtwo (pred (square (square (square (S (mul four n)))))))
bill p q = plus (plus p p) q
cost n p q c x a b t = le p eight (mul (charge n) (bill p q)) Z
amount w = unpack w (cost (length w)) Z
max a b = le a b b a
!seek i fuel w lo k bad = [j.eq i j (unpack (bits w) k bad) (le i j bad (fuel bad [n.seek i n (inc w) (S j) k bad]))] (max lo (amount (bits w)))
dbl t = L (L t)
tpl t = L (dbl t)
v1 = V one
v2 = V two
!qn n = n (dbl v1) [k.dbl (A var (qn k))]
!quote t = t [n.tpl (A v2 (qn n))] [u.tpl (A v1 (quote u))] [u v.tpl (A (A var (quote u)) (quote v))]
proj = dbl v1
bx x = dbl (lift (lift x Z) Z)
!trans t = t [n.A (A (V n) proj) proj] [u.L (trans u)] [u v.A (trans u) (bx (trans v))]
!shell d t = t V [u.L (shell (S d) u)] [u v.A (A (A (V d) proj) (bx (shell d u))) (bx (shell d v))]
ctrl h k side = A (A (A h (quote h)) (quote k)) side
front h k = shell (plus eight three) (trans (ctrl h k proj))
back h k = shell (S eight) (trans (ctrl h k (dbl var)))
!fill d u w c x t = t [n.le (S n) d (V n) (eq n d u (eq n (S d) w (eq n (plus d two) c (loop d [y.lift y Z] x))))] [a.L (fill (S d) u w c x a)] [a b.A (fill d u w c x a) (fill d u w c x b)]
!protect d t = t [n.eq n d (A (V (plus d two)) (V (plus d two))) (V n)] [a.L (protect (S d) a)] [a b.A (A (V (plus d four)) (protect d a)) (protect d b)]
dd = L (A var var)
decoder k v = dbl (tpl (A (A (A (A (V four) dd) dd) (protect Z k)) (protect Z (v k var))))
half0 d = L (A (A (A (A (A var (tpl var)) var) d) id) (A var var))
bottom b = A b b
field v p c x = A (A (A (A dd dd) c) (v c x)) p
default f c = bottom (L (f c (A var var)))
packet c x = L (A (A var c) x)
send k f side i p q a b t c x = and (path a x t) (and (path b (f c x) t) (meet (S (plus i (bill p q))) c k F T)) (packet c (side (loop (S i) (f c) x) (default f c))) id
check k f side i p q c x a b t = and (plain c Z) (and (plain x Z) (plain t Z)) (send k f side i p q a b (strip t) (strip c) (strip x)) id
dispatch k v side i = out (seek i i nil Z (check k (field v (bottom (half0 (decoder k v)))) side i) id)
main h k side i = dispatch k [c x.fill Z (front h k) (back h k) c x frame] side i
"""
def frame():
    t=db(listterm('?0','?1',pair('?c','?x')))
    def mark(u,d):
        if isinstance(u,str): return d+['?0@9','?1@9','?c','?x'].index(u)
        if isinstance(u,int): return u
        return tuple(mark(v,d+(len(u)==1)) for v in u)
    return mark(t,0)
def kernel():
    return compile_lam(base+main,'main',{'frame':data(frame())})
def controls():
    k=key()
    h=kernel()
    b=ap(h,data(h),data(k))
    return k,ap(b,db(pi)),ap(b,db(sg))
def install():
    k,u,w=controls()
    K=names(k)
    def v(c,x): return listterm(names(u),names(w),pair(c,x))
    b=half(K,v(K,'?old'))
    p=ap(b,b)
    def f(c,x): return ap(delta,delta,c,v(c,x),p)
    r=lam('z',f('c',ap('z','z')))
    return k,db(p),db(lam('c x',f('c','x'))),db(lam('c',ap(r,r)))
def summary(t):
    from functools import lru_cache
    @lru_cache(None)
    def visit(t):
        if isinstance(t,int):
            code='v'+str(t)
            n,d=t+1,1
        else:
            assert isinstance(t,tuple),t
            a=[visit(x) for x in t]
            code=('l' if len(t)==1 else 'a')+''.join(v[0] for v in a)
            n=max(0,max(v[1] for v in a)-(len(t)==1))
            d=1+sum(v[2] for v in a)
        return hashlib.sha256(code.encode('ascii')).hexdigest(),n,d
    return visit(t)
if __name__=='__main__':
    for n,t in [('frame',frame()),('K',key()),('H',kernel())]:
        print(n,*summary(t))
```
