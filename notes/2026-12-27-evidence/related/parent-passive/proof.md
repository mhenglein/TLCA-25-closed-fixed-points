# A single intervening program cannot switch cleanly

26 December 2026. Private, #149 comment 8103015341. Main 779e976.
Use finite pure untyped lambda terms, beta alone, no new constants.
Every argument, program and solution is closed unless expressly open.
Call a term a zero if it has no abstraction reduct. A program with
one periodic class has just one fixed class by the fixed-point theorem.

## 1. Statement

Fix **arbitrary** closed L,R. Let

    G_t x = L(t(R x)),                   H u = R(L u).

There are exactly two alternatives.

1. For every closed t, G_t has just one periodic class.
2. There is a closed zero W such that G_W has the following property.
   One closed Y programs all closed q at once, with

       Y(q,x) = G_W(Y(q,q x)),                                           (1)
       Y(q,x) = Y(f,y)  iff  q = f and ∃n ≥ 0, q^n x = f^n y.            (2)

The case q = I already injects all ordinary closed classes into the
fixed points. Distinct specifications q also have disjoint ranges.
Taking q to rotate a tuple of m projections while leaving an arbitrary
second component unchanged gives infinitely many cycles of every least
period m ≥ 1. Explicitly take a pair with first field one of the m
selectors, replace it by its successor (apply the old selector to the
cyclic list of successors), and retain the second field. Equation (1)
makes G_W move backwards round the cycle. Equation (2) separates the
phases and the labels.

No upper bound on the number of binders of L,R,H or on their head
behavior is needed. A singleton on some particular zero does not
imply alternative 1. The conclusion is about **some** zero, with
stronger quantifiers in §5. It does not show infinitude at the
original activated parameter.

## 2. A wait with a strict reading

Suppose G_C has two distinct periodic classes for some C. Then H C'
has two fixed classes for some C', with juxtaposition of program
names in this sentence denoting **composition**. Explicitly, R maps
the two periodic classes into periodic classes for z ↦ H(C z).
They stay distinct because equality after R would give equality
after one G_C-step, and G_C is injective on its periodic part.
Take a common multiple m > 0 of their periods and put
M z = C((H ∘ C)^(m−1) z). Thus D z = H(M z) has two different
fixed classes. Let P = point(λz.H(M z)), where

    point(A) = (λx.A(x x))(λx.A(x x))

with x fresh. Fix a D-fixed class a different from P, using any
one such witness. This choice can be nonuniform. There is no need
to recognize inequality on proposed terms.

We construct a closed zero W with both of the following properties.

* There is y such that H y differs from H(W z) for all z.
* Whenever h₁,h₂ =β H and w₁,w₂ =β W, any common reduct S of
  h₁(w₁ u),h₂(w₂ v) admits a common reduct of u,v strictly
  smaller than S in node count. The latter can be taken as
  a proper subterm, up to weakening under binders.

Use the waiting implementation of Binder return §1 (dce106aa) and
the strict reading of Common retraction §2 (779e976). We give the
argument to account for the different spellings. Write K b = λr.b
with a fresh r. Run a fair search on the wait's own syntax W for
either of the following positive certificates.

* If H(W z) = a for some z, return K(M P). This is impossible,
  since then a = H(M P) = P.
* If for some closed V,u,v the following hold at **free** y,z,

      V y W = H(y u),             V W z = H(z v),

  return K(M b), where b = point(λr.V (K(M a)) (K(M r))).
  Unfolding once yields b = V (K(M a)) W = H(M a) = a.
  Thus W = K(M a). Substitute in the first position of V
  *under the binder defining b*. The second open law gives b = P,
  impossible. We do not test u ≠ v.

Kleene's recursion theorem supplies the text for this search. As
neither reply can occur, W waits permanently. It is a zero with
cofinal stages having no proper closed zero subterm. In the cited
implementation a stage is B B C numeral with B = λd c n.c I c n d
and closed normal C. Its only redex is B B, and each miss transition
starts with a complete development. Pushing a finite path of parallel
steps past successive miss transitions decreases the number still
to be pushed by at least one per stage. Thus every reduct has a
reduction to a stage. The two shorter redex prefixes reach binders,
all other proper subterms are normal. This also supplies a common
stage after any two terms w₁,w₂ convertible to W by confluence.
The first property holds with y = M a.

For the second, mark w₁,w₂ in the indicated operator positions
and follow the two finite paths to S. The marks are zeros, so their
immediate applications persist wherever a mark survives. The operands
remain reducts of the original closed operands. Coincidence of two
operator marks at S gives the claim immediately. Otherwise advance the
outermost marks of both sets to sufficiently late stages, transporting
any nested ones. These extra reductions cannot create coincidence.
A strictly inner mark travels with its own immediate parent application,
even if that application is the whole outer mark. So it cannot rise to
the root of the outer mark. Marks in separate outer positions stay
separate. No strictly inner mark can remain at a stage. The two
remaining sets are therefore disjoint. Replace the first set by y and
the second by z, then abstract both. On the first path replay with y
for the original w₁ and omit work internal to its surviving copies.
Setting z to W restores the final second marks up to beta. The other
path is symmetric. This gives the forbidden V with genuine open laws.
This argument uses changes of spelling only to rule out noncoincidence.
The smaller join in the surviving case is inside the **original** S.

## 3. A guarded application with unrestricted labels

For readability give the literal syntax used in Guard.lean. Variables
at a call can be arbitrary terms. Use Church pairs with projections
K and K′, identity I, and the library normal encoding [h] of an SKI
tree for h. A fixed tuple of normal arguments J,S,K,I decodes it,
where J = λx y.x y, by Factor.decode and compileSound.

    load(h,a)  = a K [h] J S K I
    pack(q,x)  = ⟨I,⟨q,x⟩⟩
    f(a)       = a K′ K
    l(a)       = a K′ K′
    B          = λa.pack(f(a), f(a) l(a))
    b(a)       = a K B a
    seed(n,a)  = a K n n a
    tail(n,a)  = load(H,a) (load(W,a) seed(n,b(a)))
    N          = λn a.tail(n,a)
    E          = λa.tail(N,a)
    X(a)       = seed(N,a).

These are **literal** insertions, so H,W occur in the two normal
codes only. Both N and E are beta normal. In particular b(a) starts
with a variable when a is the bound argument. A label a is ready
when a K goes to I by weak head reduction. Every pack is ready.
If a is ready, then b(a) goes by weak head to pack(f(a), f(a) l(a)),
so it is ready too. From a = pack(q,x) up to beta and readiness,
the new label has beta class pack(q,q x).

The operator of X(a) goes by weak head to E. Consuming the last
argument gives exactly tail(N,a). The loaded operators are convertible
to H,W. Hence

    X(a) = H(W X(b(a))).

Let Z(q,x) = X(pack(q,x)). The term expression for Z uses no quotation
of q or x. It satisfies

    Z(q,x) = H(W Z(q,q x)).

## 4. Every comparison

Factor the paths to an arbitrary common reduct of X(a),X(d) for
ready labels. By weak head factorization each individual endpoint
lies in at least one of two cases.

* Early. It is p r, where p reduces to the normal form E and
  r is a reduct of that side's last argument. Indeed before the
  last supply the operator is on its path to E. The below-head
  suffix retains the last application, and confluence with a
  normal term gives the desired operator reduction.
* Late. It is a reduct of tail(N,a) or tail(N,d) on that side.

Two early readings give equal labels. Two late readings give a
strictly smaller common reduct of X(b(a)),X(b(d)) by §2. Here the
loaded programs need only be convertible to H,W.

**Mixed readings are impossible.** The late reading has the form
h(w U) →* p r with h = H and w = W up to beta. Mark the entire
argument w U. It is a zero whose every reduct has a zero operator.
It cannot cover the whole p r since p has the closed normal form E,
an abstraction. Restore the surviving marks to a variable. This
projects the reduction to an open application. On restoring the
argument as **any** y, the operator still converts to E, and the
operand r' still has r' K = I. Indeed both normalizations before the
change go to closed normal forms. They can be lifted past closed
zeros by tracking each copy separately. No zero can feed a binder,
and a normal form cannot contain a surviving closed zero. Hence the
same normal forms are reached for every change. Therefore

    H y = E r' = H(W X(b(r'))).

The last step uses only r' K = I in beta, no head-path hypothesis.
Taking y from the first property of §2 gives a contradiction.

Descent on the size of the **one** common reduct now forces equality
of labels at some common finite depth. For Z(q,x),Z(f,y) projections
give q = f and q^n x = f^n y at that depth. Conversely any such
meeting suffices by unfolding n times. This proves (2) for Z.

Finally put Y(q,x) = L(W Z(q,x)). The displayed equation for Z gives
(1). Applying R to an equality of Y values gives equality under H ∘ W,
so §2 cancels to give equality of the Z values. Congruence proves the
other direction. The two alternatives in §1 are exclusive.

## 5. Even an arbitrary totalizer

When alternative 2 holds, one may require a W from §2 outside any
one given proper c.e. beta-saturated set. Add a third reply returning
a fixed missed term on a membership proof. This reply too is impossible.

There is also a result for **any** computable totalizer τ of closed
programs. Its only promise is that τ(i) is a closed term and equals
the answer up to beta if command program i returns any closed syntax.
No condition on its failure behavior is needed.

Some i never returns, yet T = τ(i) is a zero and G_T has infinitely
many fixed classes, witnessed by the explicit sequence Y(I,e_n)
of §4 for the respective spelling T, with e_n the standard distinct
closed normal spines. In fact all beta spellings of T pass the same
distinction test. To prove this take an already constructed W from §2.
For any T =β W, the zero property, the gap and the strict property in
§2 all hold unchanged. Thus the proof of §§3-4 applies even when the
normal code for T is completely different.

Use the recursion theorem for a program i which knows the text τ(i).
Search for a binder reduct of τ(i), or any T' =β τ(i) and two distinct
indices n,m with equal Y(I,e_n),Y(I,e_m) **built from T'**. On a hit,
return W. This forces T' =β W in the second case, and τ(i) =β W in
both. Neither hit is then possible. Thus i never returns. At T the
terms are fixed by the equation of §3, which is unconditional, and
pairwise distinct by the failure of the search. Here we claim the
countable sequence, not the whole necessity in (2) at τ(i).

For any ordinary index e one can include as another event the halting
of e and on that event command an arbitrary computable answer C_e.
Then on halting τ(i) =β C_e, and on divergence the preceding conclusion
holds. Earlier spurious hits still cannot occur. This variant needs a
computable effective supply of the C_e on the successful runs. In
particular no universal totalizer between fixed L and R can guarantee
a finite number of fixed classes on **every** permanent wait while
admitting any command with two periodic classes. An evaluator promised
correct only on a restricted set of output commands may fail precisely
at the attempted return of W. No obstruction to all such special
evaluators or to finite nonsingletons in beta is claimed.

## 6. Check and limits

Guard.lean SHA-256
c3db62a556c63bb8dfe905d71552c6b41c4b336814f00cd6e2bc88c24d5e053f.
Lean 4.33.1 from formal/ at 779e976 via LEAN_NUM_THREADS=1
lake env lean -DwarningAsError=true -j1 --stdin. PASS. mixed, splitCall,
rolls, outStep, outKernel, noFinite, kernel. Axioms only propext,
Classical.choice and Quot.sound. The last three conclusions use Zero,
Gap and Strict of §2 plus the defining equations of the two outer
programs when appropriate. No proof of the wait construction, choice
of an active pair or recursion theorem is assumed as a Lean axiom or
claimed as a Lean theorem. The equality checks on closed syntax do not
use an extensionality rule.

A command-restricted totalizer that is asked only to output a particular
sequence of product programs may still evade this test. Whether there
can be a computable bound partial on all finite inputs and correct there
if a finite nonsingleton exists remains unresolved.
