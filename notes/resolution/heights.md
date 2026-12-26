# Heights in a single list of delayed trials

25 December 2026. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8067994980) and
[preliminary check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8067938445).
Base 92aeb8577f55bb3d632ef7b443324027f44b1d02. This is an ordinary argument
for a variant of [the retained key](retained-key.md). It
includes all closed solutions under pure β. It does not
establish a finite count greater than one.

**Status on 26 December.** This is a conditional calculation for a
specific list. The argument uses the self-referential print construction,
the free projection and occurrence invariant of §§3–4, and the fresh
packet argument in §6. The [review](../../reviews/heights.md) distinguishes
them from the smaller Lean checks. The [eight-round trial](payments.md)
now proves merger for some complete schedules. [Polynomial padding](padded-minimum.md)
of literal records excludes every minimum through eight left rounds
under the stated assumptions. Longer proofs remain open. The additional
tester is needed to deduce finite counts from separation.

[Node weights and a finite key test](weighted-trials.md) change the
admissions and the delivery. The intended answers stay distinct.
The modified rows are [all infinite](hidden-state.md).

## 1. The question and the bound

Suppose a proposed construction identifies its two intended
solutions. How far into a reduction could the first reason
for the identification lie? Use one program with a prescribed
delay Nᵢ ≥ 0 for each trial, chosen by any total computable rule.
We will measure a term by the least number of nested fields
at which it can show an **exact** copy of one particular program P.

Write a(y) for this height, possibly infinity. Let b(K) be
the default solution at the special key K, and L = a(b(K)).
Each approved trial i comes with a closed key cᵢ, a closed
input xᵢ and a proof from that input taking pᵢ parallel rounds
on its left arm. Use only approved i with cᵢ =β K in the minimum.
The empty minimum is infinity.

    L = 2 + minᵢ (Nᵢ + a(xᵢ)).                                    (1)

The default and P are equal in β exactly when L is finite.
In that case **every** y =β P has a(y) ≤ L, including every
spelling reached after arbitrary work. At each of the indicated
trials every reduct of Δ^((Nᵢ+2)pᵢ) xᵢ has height L. Here Δ is
one complete development of all redexes present at the start.

For example with Nᵢ = i, a merger at height 9 would require
an actual trial numbered at most 7. A height bound of 9 has
not been proved. Raising the delays changes the program.
Section 7 explains the issue in trying to do this after a
comparison has been given.

## 2. One link per trial

Use I = λx.x, δ = λx.x x, Ω = δ δ and [c,x] = λh.h c x.
A zero has no abstraction reduct. Retain the tester K of
[the original construction](retained-key.md#1-the-terms).
We need its testing property only in the final conditional
count. In particular K here is closed and does not use a
formal parameter of the decoder. Put

    V(c,x) = List([c,x])
    F_c(x) = Ω c V(c,x) P
    R_c = λz.F_c(z z)                    b(c) = R_c R_c.

Use literal insertion everywhere, avoiding capture. For Tʲ
replace every application M N recursively by j Mʲ Nʲ.
In V(K,□) translate with the hole as an atom, then put
s s in the hole **without** translating it. Use

    M = λi l d.d
    D = λj r s t u. j δ δ Kʲ Vʲ(K,s s)
    B = λx.x M x D I (x x)
    P = B B.

Both halves of P are normal. With H = B M B D I,
P → H P →* F_K(P), and H and P are zeros. In particular
the terminal P on the right of F_K(P) is separate from the
old P in the list. The [head calculation](retained-key.md#1-the-terms)
applies to the list below.

For clarity these are the
[normal list generators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-without-return.md#2-normal-generators).
Take a fresh a bound around the list. The initial level is t₀.
There are two programs U(t), W(t) and a successor S(t), normal
on the free name t. At level i write tᵢ for the normal index.

    f₀ = λf g t y z. f f g t (a U(t)) ((f f g S(t) y (g f g S(t))) z)
    g₀ = λf g t. (f f g S(t) (a W(t)) (g f g S(t))) (g f g t)
    Aᵢ(x,z) = f₀ f₀ g₀ tᵢ (a x) z
    Gᵢ = g₀ f₀ g₀ tᵢ
    Jᵢ(x) = Aᵢ(x,Gᵢ)
    List(x) = λa.J₀(x).

Parentheses around names such as S(t) indicate one inlined
expression. In five and three head supplies respectively,
normalizing the new indices, the two expansions are

    Aᵢ(x,z) →* Aᵢ(U(tᵢ), Jᵢ₊₁(x) z)
    Gᵢ      →* Jᵢ₊₁(W(tᵢ)) Gᵢ.                                   (2)

The *old* wrapper a x travels in the first expansion. There
is one copy of it. At a given node of this finite tree of
lists, f front and g back expansions give the following
sequence of sources for the root and the inputs of its children
in order, before their own expansions.

    f fronts, the incoming token, g backs.

Enumerate proposed finite certificates by i ≥ 0. Check the
syntax, closedness and literal endpoints of

    xᵢ ⇒^pᵢ Tᵢ ⇐^qᵢ F_{cᵢ}(xᵢ).

Here ⇒ is ordinary parallel β with idling. To use the original
finite key test, reject also if cᵢ and K have a common reduct
within i + 2pᵢ + qᵢ + 1 total parallel rounds. This is a finite
search. The exact threshold is immaterial here. At rejection
print I on both sides. Otherwise at this level print

    U(tᵢ) →* [cᵢ,vᵢ]                W(tᵢ) →* [cᵢ,b(cᵢ)]
    Xᵢ = F_{cᵢ}^Nᵢ(xᵢ)              vᵢ = F_{cᵢ}(Xᵢ).              (3)

Each F in this formula has the same closed terminal P. We
do not assume the sparse price bounds of retained-key §2 for
this variant. Section 3 gives its different delivery property.

The syntax in the check can include the checking program.
As in [the earlier construction](retained-key.md#trials-and-coverage),
use ordinary computable self-reference on the two programs.
Given indices for the programs, the templates in this note
build their literal lambda terms, list, decoder, P, F and b
by finite operations on syntax. Checking a proposed proof
uses finite trees and a bounded search. Building the two
answers uses no execution of either answer or recursive
call of the checking program. Fix the two indices together,
using a side bit if desired. This gives total code producers.
The programs in §3 take their text from those indices.

**Coverage.** Write l = [cᵢ,vᵢ] and r = [cᵢ,b(cᵢ)]. Start from
List(l) and List(r). After i identical front expansions along the
old token, we compare Jᵢ(l) and Jᵢ(r) in the same context. Expand
the Gᵢ tail once on the l side and the front once on the r side.
After delivery both terms have the same subterm in that context,

    Aᵢ(l, Jᵢ₊₁(r) Gᵢ).

This proves List(l) =β List(r) **by construction**. The certificate
fixes xᵢ under F_{cᵢ}, hence every indicated iterate, including vᵢ,
is β-equal to xᵢ and fixed. The default is fixed by unfolding R.
By congruence with the same key and the same terminal P,

    vᵢ =β F_{cᵢ}(vᵢ) = Ω cᵢ List(l) P
        =β Ω cᵢ List(r) P = F_{cᵢ}(b(cᵢ)) =β b(cᵢ).

There is no cancellation of List or projection from an arbitrary
join. The threshold is used only to reject short key comparisons.
No bound on the cost of the displayed conversions is needed here.

For **every** c not β-equal to K, each closed
fixed x has a certificate by confluence, and the negative
test cannot reject it. It follows that b(c) gives the unique
fixed class there. Agreement on all finite observations would
not have sufficed for this conclusion.

Thus P ≠β b(K) for this same program would give the
[exceptional row construction](retained-key.md#trials-and-coverage)
and [arbitrary positive finite counts](../../research/claims/C027.md).
This route would not require exhausting the K row itself.

## 3. Printing without opening the bottom

Call a contracted redex *free* if the operator or the operand
is literally I or starts with at least two lambdas. A free
path uses only these contractions. We need two properties.

1. If x reaches v by a free path and reaches y by any path,
   then y reaches a reduct of v by a free path. Project across
   each parallel step. Copies of either qualifying shape
   retain the shape under substitution and internal reduction.
   If a selected contraction is itself taken on the other
   path, it has no residual to charge. The case of an enclosing
   contraction uses simultaneous substitution on the copies.
   This proves the free square, then the rectangle by induction.
2. Free steps cannot contract P at its root. B has one binder,
   differs from I, and is normal. We only apply this observation
   at an occurrence which is itself preserved by the exterior.

Here is a delivery proof using only the two-binder part of
the test. Use π = λx y.x, σ = λx y.y and box(u) = λa b.u
with fresh names. A first translation on arbitrary terms is

    tr(x) = x π π
    tr(λx.M) = λx.tr(M)
    tr(M N) = tr(M) box(tr(N)).

Each β-step M → N gives tr(M) →* tr(N) for free. At the
redex supply the box and at each substituted use remove
its two binders by the two projections π. Each contracted
argument has two binders. This also works in contexts under
binders.

Use Scott numerals 0̄ = π and succ(n) = λe c.c n. For a closed
term v let code(v) = λa b.Q(v), using fresh a,b and

    Q(x) = x        Q(M N) = a Q(M) Q(N)        Q(λx.M) = b (λx.Q(M)).

For either side let C be a closed program taking ī to
code(v) for the intended literal answer v. This uses ordinary
lambda representation of computable functions on syntax,
as in [literal dispatch](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-endpoint.md#literal-dispatch-and-sparse-addresses).
One can compute a first-order syntax tree and fold it
under a,b, using an environment for the variables and
extending it at each binder. The result is a normal code.
An output need not itself have a normal form.

For a second translation put

    E = λf g.(f π π) (g π π)
    Gⱼ(x) = x
    Gⱼ(λx.M) = λx.Gⱼ(M)
    Gⱼ(M N) = j box(Gⱼ(M)) box(Gⱼ(N)).

It is normal for a neutral normal head j. At j = E it
restores the original term for free. Restore both children
under their boxes and use the two supplies and four
projections at this application. Stop before doing any
work on the restored application itself.

For fresh j use handlers Aⱼ = λf g.j f g and
D₀ = λf x.(f π π) box(x). Then

    tr(code(v)) box(Aⱼ) box(D₀) →* Gⱼ(v)

for free. At an application the two translated children are
already in boxes and Aⱼ leaves them there. At a binder D₀
removes the box of the translated abstraction and supplies
box(x) for the new bound name. Each variable then removes
its box by tr(x). These actions prove the assertion by induction
on the encoded syntax under the corresponding environment.

Take the actual levels and program

    tᵢ = λd.d E tr(ī)
    S(t) = λd.d E (λe c.c π π box(t σ))
    Raw(t) = G_{t π}((λj.tr(C) box(t σ) box(Aⱼ) box(D₀)) E).

Use Raw(t) for U(t) or W(t) with the appropriate C. The
outer G translates every application in its argument, leaving
the inserted heads t π alone. All templates are normal on a
free t. The two projections of tᵢ deliver E and tr(ī) for
free. The latter term starts with two binders. Consequently
S(tᵢ) reaches tᵢ₊₁ for free, also for the nested, initially
unnormalized inputs by induction. Now restore the shell by G,
run tr(C) under j, use the handlers and supply E. The resulting
G_E(v) delivers **literal v** for free. The argument applies
even with a very long computation of the syntax or the delay.

## 4. Finding a printed pair in an unfinished list

We need less than the full
[ordered projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions).
In any reduct of List([c,x]), open its outer binder at a.
Consider an occurrence a [d,y] for **closed** d,y. There are
only two possibilities.

* It is the original wrapper. Then c →* d and x →* y.
* It is a print. After filling pending parameters, the particular
  raw term tracked at this occurrence **reduces forward to [d,y]**.
  From that same raw term there is a free delivery. Some approved
  literal packet [cᵢ,w] on
  either side of (3) and [d,y] have a common reduct. The
  path **from [d,y]** can be taken free, also on the
  second component.

The use of an unfinished list matters. Finishing the whole
tree before finding the pair could advance y at an arbitrary
cost.

Here is a way to track just the data necessary for this claim.
Keep the bracket a w as one atom, allowing reductions inside w.
This is justified since a is free and the expression is used
only as a wrapper. An atom is either the old wrapper or one
of the raw programs in a copy of f₀ or g₀. Actual and pending
indices can be handled without choosing the level of a node
in an unfinished tree.

For details, assign sorts to the exterior of (2). Let T be the
sort of tails, Y the sort of wrappers and N the sort of indices.
Use recursive sorts

    F = F → G → N → Y → T → T
    G = F → G → N → T.

These are labels for this untyped syntax. Use also the
[application rule added on review](../../reviews/heights.md#the-application-of-a-child-to-a-tail).
Two terms of sort T can form an application of sort T.
No exterior abstraction has sort T. This allows the completed
child in f₀ to take z, and the one in g₀ to take the terminal.
It does not assign arbitrary abstractions a recursive function
type. We use no normalization or type inference result.
Regard indices and wrappers as abstract
base expressions. In particular S(t) is a constructor on indices,
and the only free data that a raw atom may take from an exterior
binder are indices. Give f₀ and g₀ the sorts F and G. The two
applications to themselves or to one another in (2) then have
the indicated supplies.

Track W for the original wrapper by starting with a free Y name
in its place. Treat all variables of sorts Y and T as linear.
The templates use each such bound variable once, and the initial
expression uses W once. The repeated arguments of sorts F,G,N
contain no free linear variable. Indeed exterior expressions of
sort F or G here are the templates or their corresponding
parameters, and index expressions have only index parameters.
This follows directly by following the exposed argument lists.
The result after a nonempty prefix of supplies to F or G is
never F or G. Only index expressions have sort N. Thus substitution
preserves the discipline, including an expansion inside a partial
application. More explicitly, contracting in a linear argument
places it once, and contraction in any other argument can copy
or discard no free linear variable. This tracks the old W exactly
once. Substituting its actual wrapper has no effect on the exterior
redexes, and its payload can be reduced only internally.
This works also with a free hole z in [c,z]. In the additional
T application split the linear names between the two parts.
The operator retains T under internal work and hence cannot
expose an abstraction. These facts follow together by induction
on the reduction step, using the substitution argument above
at ordinary supplies. The two parts can only reduce independently.

For an index expression with pending parameters, maintain the
following invariant. On filling those parameters by arbitrary
literal iterates S^n(t₀), the expression is a reduct of some
S^m(t₀). For a raw atom the corresponding assertion is that its
payload after filling is a reduct of Raw(S^m(t₀)). The assertion
is true at the free templates and is stable under reductions
inside the expressions. At an index substitution, first use the
invariant for the argument. Use the resulting **unreduced**
iterate for that formal parameter in the old invariant. Reduce
its copies to the supplied argument. This proves the substitution
case even if only some of the supplies have taken place. Fresh
names avoid capture. These checks cover all steps, since
a reduction is internal to an atom or index, an exterior
supply, or under a binder or application of the same kinds.

Now [d,y] is closed, so filling pending names, for example
all by t₀, leaves it unchanged. The raw from the invariant
has a free delivery by §3. Project it over the path to [d,y].
The result is a free path from that very pair to a reduct of
the literal answer. A filler I is impossible, by the distinct
head spines under the lambda. On an actual pair all remaining
work is inside its two components. This proves the claim.

## 5. The old height and the minimum

An open field C[z] is any reduct of F_K(z) at a fresh name.
There is just one z, in the old pair. It persists under all
further reductions by §4. In particular C[y] has no redex
crossing the boundary of y. A reduction in it consists of
work in the exterior and in the old input. Define

    A(0) = {P}
    A(h+1) = { C[y] | y ∈ A(h) }
    a(y) = min { h | y →* w for some w ∈ A(h) }.

This counts old fields, not time steps. A reading specifies
the choices in this definition. A free reduction of a recorded
A(h) stays in A(h) by induction, since its literal bottom P
cannot be contracted. Height is nondecreasing under arbitrary
forward reduction, by inclusion of reduct sets. It is unchanged
by a free path, by projecting that path over any recorded
reading.

**Cofinality.** Finite a(y) implies y =β P by F_K(P) =β P.
For the converse, Δ⁸P has a literal P at the old site. More
precisely put O[z] = Ω K V(K,z). Then

    Δ⁸P = (λt u.(Δ O[z])[P/z]) D I (Δ⁷P).                          (4)

The first eight head contractions are B B, B M, the three
supplies to M, then the j,r,s supplies to D. Until j arrives
the decoder is normal. In round seven r is discarded and the
identity guards inside are removed, leaving O[s s]. In
round eight this expression develops with s still a free
parameter of the body while the supply of B makes the new
B B. The newly created redex is too late to fire. The terminal
on the right has developed independently since round one.
This gives (4), up to bound names.

Thus Δ⁸P = N[P] for an open N which reduces to a reduct of
F_K(z) in the two remaining supplies, **both free**, the
second by its operand I. Complete development commutes with
filling a free name by a closed zero if one develops the
filling too. At an application, a zero cannot reveal a lambda
at the start of the round. The existing root case uses ordinary
substitution. This proves the assertion by induction and
allows iteration since reducts remain zeros. Consequently
Δ^(8h)P reaches A(h) by induction on h, using the open
exterior in (4). Any y =β P reaches a sufficiently late
such development by confluence and the parallel triangle
as in [the full rounds argument](prescribed.md#4-prescribing-the-rounds).
This proves the converse.

**Field bound.** Take e to be the minimum height among the
two ends in (3) at cᵢ =β K and all b(d) at d =β K. Here
ends means the second components. For any closed x and d =β K,

    1 + min(e,a(x)) ≤ a(F_d(x)) ≤ 1 + a(x).                         (5)

The same bounds hold if we first reduce the exterior of
F_d(z) and then fill by x. For the upper bound join the
exterior with F_K(z) in the open, then take the chosen
reading of x. For the lower bound it suffices to start at
F_d(x). It cannot reach P since its left operand is a zero
and B is an abstraction. Suppose it reaches C[y] in A(h+1).
The chosen old wrapper of C has argument [k,y] for a reduct
k of K. It occurs in the list of F_d(x). Use §4 at **this**
position. The original wrapper gives x →* y. Otherwise a
printed end w at a key β-equal to K reaches a free reduct
of y, hence an A(h). In either case h ≥ min(e,a(x)).

**No default can minimize at finite e.** Any reading from
b(d) requires opening its root. With the root intact the
left half is an abstraction, unlike the operator at positive
height, and cannot become B since its body has head Ω.
Opening first gives F_d(b(d)). Prior reductions in the two
halves can be replayed after opening, copying the work on the
argument at the two sites. Hence (5) gives a(b(d)) ≥ e+1.

If e is finite, some vᵢ therefore attains it. From (5),
a(Xᵢ) ≤ e−1. Conversely every such input gives e ≤ 1+a(Xᵢ).
Applying (5) repeatedly gives

    min(a(xᵢ)+Nᵢ,e+1) ≤ a(Xᵢ) ≤ a(xᵢ)+Nᵢ.

At a minimizing vᵢ the cutoff at e+1 is impossible.
It follows that e = 1 + minᵢ (Nᵢ+a(xᵢ)), also when e is
infinite. In the finite case vᵢ =β b(K) by §2 and vᵢ =β P
by cofinality. Thus a merger is equivalent to finite e.
We still need the exact upper bound for the default.

## 6. A fresh packet after arbitrary work

By cofinality and the approved-link calculation in §2, finite e
already implies b(K) =β P. We now use that merger to bound
heights after arbitrary prior work. Assume L finite and choose a minimizing vᵢ as above. We prove
that **every** y =β P reaches C[vᵢ] for some open field C.
Freshness here means literal arrival of vᵢ, with no work in
that copy. We need not preserve an earlier reading of y.

Take a finite join of y and F_K(b(K)). On the latter side
continue to a finished tree of (2). For completeness, from a
finished tree advance every old node and every old terminal
G by one complete expansion and develop all previous payloads.
This extends a full round. The only other redexes initially
present are the starts f₀ f₀ and g₀ f₀. Take these, then finish
the supplies and normalize the new indices. Old children travel
linearly. Starting at the initial tree, m such advances therefore
extend m full rounds by monotonicity of Δ on reductions. The
parallel triangle gives the required continuation from any
finite history. Work on the outer key and terminal is independent.

Follow the historic incoming [K,b(K)] to depth i. If it is
shallower, take more front steps there. If deeper, stop on its
path at depth i. In the open history from F_K(z) repeat the same
front and back counts at the ancestors, copying off-path trees
and joining their corresponding payloads. At the chosen node
do the following.

* On the y side take **one more front** and deliver [cᵢ,vᵢ].
  The preceding root becomes the input to a fresh first child.
  If the counts at this node were f,g, there are now f+g+1
  children.
* On the open side take zero fronts and f+g+1 backs. The
  incoming [K,z] stays at the root. Match its key to cᵢ
  by advancing both keys. Leave vᵢ untouched.

Every child input on the open side now comes from the back
at i. Each corresponding child on the y side started from a
front, a back or the historic input. All three are β-equal
by (3), coverage and cᵢ =β K. The historic input could have
been worked on for arbitrarily long. Replay each child's
tree with this replacement at its incoming token. At every
corresponding position the sources are β-equal, so finite
joins inside the payloads finish the matching. With z filled
by the untouched vᵢ this gives exactly the claimed C[vᵢ].

Taking a height-e reading of vᵢ gives a(y) ≤ e+1 for all
such y. In particular L = e+1, proving (1). When e is
infinite we already have L infinite. At a finite minimum,
a(vᵢ) = L−1 and a(F_{cᵢ}(vᵢ)) = L by (5). This rise by
one follows from the field bound alone. The extra content
of (1) is the characterization of the original minimizing
inputs.

### Saturation

Still under the merger, (5) and the uniform ceiling give
for y =β P and any field C at a key β-equal to K

    a(C[y]) = min(L,1+a(y)).                                      (6)

Indeed below e the old upper bound is sharp, and at or above
e the lower bound is L. Iterating and using (3) gives
a(xᵢ) ≥ L−Nᵢ−2 for every eligible input.

The left arm of the input certificate has pᵢ rounds.
By the parallel triangle F_{cᵢ}(xᵢ) →* Δ^pᵢ xᵢ.
Apply any t full rounds to this relation. Since xᵢ is
β-equal to P, it is a zero, so the developed left term
is still an exterior around Δ^t xᵢ. Hence

    a(Δ^(pᵢ+t) xᵢ) ≥ min(L,1+a(Δ^t xᵢ)).

After Nᵢ+2 such increments every further reduct has height
L. In particular this is a bound from the **original**
xᵢ, even if a different level is encountered in every
comparison. It does not say that the original height was L.

There is an exact calibration at P. With L infinite if
there is no merger,

    a(Δ^t P) = min(L,ceil(t/8)).                                   (7)

In (4) project the two free supplies in the open exterior
over u further full developments. This gives another free
path to a field. Fill by Δ^u P. The source is Δ^(8+u)P by
zero substitution. Free paths preserve height, giving
the one-unit recurrence by (6), or by (5) alone if e is
infinite. Heights at rounds one through eight are one.
They are at most one by (4) and monotonicity, and the first
step H P cannot return to P because H is a zero. This proves
(7). In particular a join of P with b(K), or with any
spelling of height L in the merged class, forces L ≤ ceil(p/8)
when the P side takes p parallel rounds. The joined term has
height L by monotonicity and the ceiling, and reduces to Δ^p P.
The height of the other endpoint matters. P joins itself in
zero rounds.

## 7. A single program versus a change of program

The measure in §5 can be read without choosing a reduction
strategy. For a closed Y it is the least h such that

    Y →* C[P]             C[z] =β F_Kʰ(z) at a fresh name z.      (8)

Indeed join the open terms and replay the exterior on P. This
gives a reduct of the open power with P inserted literally.
By §4 its h old sites are nested, each argument independent
of the exterior. Conversely every reading of §5 arises from
such a reduct. This proves (8) even if an intermediate open
context duplicates or erases holes.

Thus for a **fixed target** P, any beta-equal change of the
operator at a fresh name leaves the height of every spelling
unchanged. Even a change of target from P to P′ in the same
class with finite recovery in both directions can change the
heights by only an additive constant in each direction.
To see this, substitute a witness recovering P′ from P in
all the holes of a witness for Y. The powers add by open
substitution. Then interchange the two targets.

The normal template makes changing the exponents by editing
the program particularly restrictive. Suppose two lists of
the form in §2 on **any** two inputs have a common reduct.
Then the literal normal f₀,g₀,t₀ on the two sides already
agree up to bound names. Open the lists at a and continue
the first history to a finished tree as in §6. At its root
there is an abstraction in operator position with exactly
five arguments. Factor the second history to this very
endpoint by [exact weak head factorization](../../formal/FrontierResearch/WeakHead.lean#L284).
Every complete five-supply block at the root returns to a
head with five arguments and the original f₀ as head and
first operand, g₀ as second operand and t₀ as third. The
intermediate heads have strictly fewer arguments. The
remaining internal steps preserve this spine and do not
alter the three normal operands. This proves the assertion.
The same reasoning applies to equality even at one pair of
closed outputs of the fields, by projection past Ω.

In particular, changing the numerical program in the templates
requires checking the actual resulting syntax. Agreement of
the **answers** of each numerical print up to beta is not the
needed open equality. And doing arbitrary preparatory work
in an unmodified list does not eliminate the fresh front in
§6. There a single fixed i remains usable after every finite
history. The [separate test with a table](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8069003429)
instead uses nonnormal function templates and can prepare
entries *before* any lookup.

Stop the attempt to raise (1) without limit by changing just
the finite preparation of these normal templates. The question
left for this installation is whether a certified input at an
eligible key can attain the finite minimum in (1). The bound
on time to saturation applies after assuming the merger and
does not decide that question. [The later comparison](payments.md)
gives such a minimizer for some fixed schedules and explains
which part of the proof depends on the enumeration.

## 8. Scope of the checks

On the base above, from `formal/` build
`lake build FrontierResearch.FastestPoint.Development`, then pipe
each linked Lean block separately through
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
Lean 4.33.1 passed all three. Each digest is SHA-256 on the
source inside its fence including the final newline.

* [FreePair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8069806983)
  `875e11774665f312e333258ea13baa20df7ebcd69c46ba6a575e0ce46d40cd36`.
  Theorems `project` and `frozen` check the projection of
  free paths and the unchanged self-application in §3 on actual
  lambda terms, with a normal disallowed half. This does not
  check the list invariant of §4.
* [HeightMinimum](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8067938445)
  `c1691638acf32848a174de5f3ab8863597bdd1d36f69c2b6f4653c4d2a451d18`.
  The minimum and the default calculation are tested on an
  abstract predicate for bounded readings. The hypotheses are
  the field bounds (also for vᵢ), the opening of a default,
  the back as a reduct of that default and the front/back
  comparison of §6. In `delayed_default` use Nᵢ for the number
  of fields before the last wrapping of Xᵢ in (3).
* [Profile](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8069806983)
  `88e499523124a82353ea4b0acdbeb4397345072dc3bbf51a956e7bcdb293e511`.
  The stationary descent test proves the parallel transport
  on terms. It tests saturation conditional on the system of
  bounds and the recurrence. For `stop` take n = Nᵢ+2 and the
  original comparison of (3). Use the finite cap only when
  there is a merger. Extend a arbitrarily off that class.

For clarity, the last input also yields a cost restriction.
If i minimizes (1), compare xᵢ with u, paying l rounds from
xᵢ. Compare u with a nest of m exteriors on u at keys β-equal
to K, paying p rounds from u. On both comparisons the other
arm can have arbitrary length. For every integer k ≥ 0,

    8 min(Nᵢ+2,km) ≤ l + kp + 7.                                  (9)

Indeed (6) on a nest gives the required recurrence after
any number of developments since u is a zero. The growth
hypothesis in `price` holds on this class. Project t full
developments of y onto a reading (8) of least height h, using
monotonicity of Δ on reductions. The developed reading has the
same open exterior developed t times and ΔᵗP substituted.
By (7) and composition in (8) this gives
a(Δᵗy) ≤ a(y) + ceil(t/8). Now apply `price` with n+1 = Nᵢ+2.
Neither (9) nor the saturation time excludes a very costly
first comparison. The [cost test](minimum-test.md) excludes a
short left arm at a minimizer and explains why delayed keys alone
do not answer the question.

From the root run
`python3.12 experiments/resolution/heights.py` (Python 3.12.5,
deterministic). It checks 20 literal deliveries including
non-normal answers, with 11,700 shell, 90 index, 1,135
controller and 380 final delivery contractions. It checks
(4) on a finite test key and list, including a negative
control that develops P one round too early. The eighth term
has 36,172 syntax nodes. These tests cover neither a full
self-interpreter nor the quantification over closed inputs.

See the [independent review and response](../../reviews/heights.md) for the scope of the calculation.
