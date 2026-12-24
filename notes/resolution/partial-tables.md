# What a partial model can see at a fixed point

23 December 2026. #149. Draft 1f7427f. Pure beta on all finite
terms, closed unless indicated.

## Question and tests

The orders consultation suggested using a finite partial model
of reduction in the sense of [Selinger, §§4.3–4.4](https://www.mscs.dal.ca/~selinger/papers/order.pdf)
to certify two different fixed points even when both are
unsolvable. A direct search for a finite set using such a
certificate must also exclude all the unobserved solutions.

First ask whether a single defined reduct forces that all
closed terms can be interpreted. Check precisely where the
argument needs at least one defined entry per row. Test the
implication using [C006](../../research/claims/C006.md) before
trying to use such a certificate in a finite example. Then try
the specific operation x ↦ Ω x and two different self-application
expressions, enumerating small total tables as necessary. Check
any proposed example directly and in temporary Lean. Distinguish
equality of semantic fixed values from an equality of actual
terms. For the global question we would still need to force
detection of a difference from an arbitrary pair or dispose
of the case in which every such test is silent.

## 1. Which order argument was checked?

The original test of the orders consultation was whether the
supposed finite set of fixed classes gives a forbidden order on
the term algebra. The useful calculation is more specific than
the assertion that every compatible partial order is trivial.

Use the h,f of [Selinger, Lemmas 1 and 2 and Theorem 3](https://www.mscs.dal.ca/~selinger/papers/order.pdf)
and the four-input context

    h = λz y x.z z y (z z y (z z y x))
    f = h h
    A a b c d = λx.f a (f b (f c (f d x))).

If u ≤ v in a preorder on closed beta classes preserved by
application, put a=s u and b=s v at fresh s. Then

    λs.A a a a b  ≤  λs.A a a b b  ≤  λs.A a b b b  =  λs.A a a a b.

The inequalities use closed unary programs changing one argument
at a time under λs. No order rule for abstraction is needed.
The equation follows by expanding the triple of identical letters.
If u and v differ, the two middle readings of the chain are
beta-distinct. Indeed replace s applied to any reduct of u or v
by one of two distinct free names. These cases are disjoint by
confluence, and the indicated applications survive as wholes
unless erased. Equality would contradict Selinger's inequality
at variables. All three expressions are unsolvable, since f a x
continues to unfold at its head.

This gives a pair in the symmetric part of the preorder, for
every edge. To refute such an edge by observing fixed-point
membership through arbitrary contexts one would still have to
distinguish the two readings inside one Böhm class. Finiteness
also cannot directly supply a nonconstant closed program with
range in the finite set. Even requiring that only outside a
proper c.e. union of beta classes suffices to force constancy.
Indeed the exceptional set and the finitely many inverse images
of the proposed values form a finite c.e. invariant cover.
One set in the cover is universal. Otherwise a term waiting
for its own first membership proof can return a chosen element
outside that set, by numerical self-reference. The exceptional
set is proper by hypothesis.

These are restrictions on the argument. They do not prove that
a contradiction from an order could never be derived. In
particular, impossibility of the desired partial order without
the finiteness assumption is exactly what would make a successful
conditional derivation useful.

## 2. A finite table cannot support a finite example

Use Selinger's partial syntactical models, Definition 15 and
Proposition 16. The application table may itself be partial.
A defined value survives beta reduction, so a term has at most
one value **at reducts**, even when the term itself has no value.
Write M ⇓ u if some reduct has value u. On closed terms this is
beta invariant by confluence. Take a model with the usual
weakening convention, so a closed subterm has the same value at
each valuation. We only need pure terms without model constants.

**Theorem.** Suppose the model takes only finitely many values
on closed terms and at least two of these values occur. If any
one closed fixed point of F has a value at a reduct, F has either
just one or countably infinitely many closed fixed classes.
In particular, two different defined values at reducts of closed
fixed points force the infinite case. The bound is on the
*closed image* in the model, with no bound on its carrier.

**Subterms.** In a model with at least two closed values, an
interpreted abstraction must have a body defined for at least
one assignment to the bound name. This is immediate if its row
has a defined entry. Here is why dead rows do not evade the test.
Suppose λx.M has value z but M is undefined for every assignment
to x at the given valuation. The abstraction monotonicity axiom
with directed equality forces every closed abstraction to have
value z. The body has empty domain of definition here,
so its meaning is below that of every other body. Also z has
an empty row by the abstraction application axiom. By induction
every defined closed term has value z. Indeed the only other
case would be an application with a defined closed operator,
which by induction has value z and cannot act. This contradicts
the two closed values.

In an application with a value, both subterms have values.
Thus from any defined term, even open, one can descend to any
particular subterm, choosing assignments under binders. Any
literal closed subterm has a value.

**Universal generation.** Suppose the count were finite above
one. By C006, starting with our defined reduct of the fixed
point, every closed term occurs literally in some further reduct.
Every one of these reducts has a value. Hence every closed term
has a value and the closed values form a total applicative
algebra. Now take I=λv.v and K a=λv.a for fresh v. Applying
K a to I recovers a, so the map on values induced by K is
injective, hence surjective. Thus I is a constant on closed
values, contradicting nontriviality. Equivalently, I,K I,K(K I),…
would have pairwise distinct values by cancelling common K's.
This proves the theorem.

The upper bound cannot just be omitted. The ordinary term model
is total, with an infinite closed image. On the other hand,
the argument works with an infinite **effectively computed**
image in place of a finite one if defined values can be
enumerated with decidable equality. An everywhere defined
invariant with two decidably different outputs is impossible
by the same self-reference argument as in §1.

### Closed observations, even after reduction

Here is a further restriction for models whose defined values
on closed terms can be enumerated with decidable equality.
This includes the models obtained by the finite table rule in
Selinger's Corollary 19. Assume again that two closed values
occur. If a closed context C distinguishes two fixed classes
by different values at reducts, or even by existence of such a
value, then there is a **closed injection of all closed classes**
into the fixed classes of F.

Indeed not every closed term can have a value at a reduct.
Otherwise dovetail reduction and the enumeration of values to
get a total invariant and use the argument of §1. Take a closed
M with no value at a reduct. If C[X] has a value at a reduct,
every reduct of C[X] can reach a defined one by confluence.
None of these defined ones can contain any reduct of M, by the
subterm argument. Therefore C[X] misses M cofinally in the
sense of [Delayed names §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/delayed-names.md#1-a-fixed-point-outside-all-classes-missing-a-payload).
Apply that result to the closed unary context, abstracting its
hole. If its constructed program is not an injection then
C[Fᵏ z] = C[X] at fresh z for sufficiently large k. Every fixed
point lies in the required deep image. Substitution of the
other fixed point gives equality, a contradiction.

The extra effectiveness assumption concerns observations at
reducts. The proof for a fixed point itself used literal
occurrence, so did not need this assumption for a finite
closed image.

## 3. Two elements suffice for actual fixed points

The finite-table test proposed after the order calculation has
an affirmative answer. Here application is total but term
interpretation is partial. Use the rows

    ·   0 1
    0   0 1
    1   0 0

They are distinct. By Selinger's Corollary 19, a closed abstraction
denotes the element whose row represents its body whenever that
row exists. For several arguments check the table successively
on all inputs. Denotations of reducts give sound certificates of
inequality, even if some other terms have no representing row.

Take δ=λx.x x and Ω=δ δ. Every diagonal entry is zero so δ
denotes 1 and Ω denotes 0. For any closed H denoting 0, put

    R = λx.H (x x)
    P = λx y.H (x x y)
    r = R R,                 p = P P δ.

Then r → H r and p →² H p. Both R and P denote 1. For R
this is the diagonal calculation again. For P, at each x
the body as a function of y is the identity, represented by
0, and the constant 0 is represented by 1. Thus r denotes 0
and p denotes 1. By §2, **every** H denoting 0 in this table
has countably infinitely many fixed classes.

Two instances are H=Ω and the proposed H=λx z.f x z of §1.
For the latter, h denotes 1. For each value of its first
argument the diagonal contributes 0. Applying this to y gives
y and iterating the action of y three times agrees with acting
once. This is exactly the equation for the row of h at all
three arguments. So f and the indicated H denote 0. All their
fixed points are unsolvable, by the head expansion for f and
the idle head of Ω in the respective cases. Thus the distinct
values occur at genuine fixed points agreeing on all finite
Böhm observations.

## 4. Every number of defined fixed values for one operator

Keep H=Ω. For every integer N ≥ 2 use the initial segment
0,…,N−1, or use all natural numbers, with the following table.

    0 · j = j,           (i+1) · 0 = i,           (i+1) · (j+1) = 0.

Each segment is closed. Columns 0,1 separate all rows. Again
δ denotes 1 and Ω denotes 0. P of §3 denotes 1, so for every
closed argument A the term P P A is a fixed point, with the
value of A whenever this is defined. Put

    A₀ = Ω,          A₁ = δ,          Aᵢ₊₁ = λx.x Aᵢ    (i ≥ 1).

Every available i has value i at Aᵢ. Indeed for i ≥ 1 the
function x ↦ x · i has value i at x=0 and zero elsewhere.
It is row i+1 when that row is available. This proves attainment
of every possible value by a fixed term, and gives a single
sequence of actual pairwise different closed fixed terms.
The one-element total table supplies the remaining case N=1.
This classification concerns the **defined values** of beta
fixed terms in these models. The count modulo beta stays
countably infinite for this one operator in every case.

## 5. Checks, scope and handoff

The consultation supplied the order and local range calculations
and proposed the model search. Its external report has SHA-256
fcfb3f5bbca5e8fc29f3c6d0ebc56a7a127872ab0caedc26027dbe051b58088a.
I rechecked the source hypotheses and the three-element table.
Here is the distinction between that table and §3. In the
published table on k,0,1 no closed term can denote 1. In fact
at valuations in {k,0}, these two values are closed under
application, and row 1 at 0 returns 1. Induction therefore
excludes 1 at an abstraction too. Other choices of table do
not obey that restriction. The search for §§3–4 and the use
of universal generation above are additional checks after the
consultation.

On draft 1f7427f the exploratory search used Python 3.12.5
on [sel_search.py](../../experiments/resolution/sel_search.py), SHA-256
3dd5bddbde1a10f567e78503eb0b798cdbb9de837cd453729a56b7d0e0db8be1.
Enumerate binary total tables of orders 2 then 3 lexicographically
in row order, rejecting repeated rows. Require representatives
for δ,R,P of §3 with H=Ω and try δ,Ω,R,P as operands of P P.
Stop at different values for R R and a P P application. The
first witness occurred already at size 2 with operand δ. There
was no random choice or negative inference. The tables in §§3–4
are checked directly, independently of this search.

From formal/ use Lean 4.33.1 with `lake env lean --stdin`
on the following external tests. Each passed.

* QL1_selinger_table.lean, SHA-256
  7b966e34ca40d823d3041dbbeba6818cbd6e4f6d742a92e49a5e570bb08ec8e3.
  Replayed the consultation's check for Selinger's published
  table. The printed axioms are empty.
* PartialTable.lean, SHA-256
  593bf8e0bd5c946d475818f0e0726903bdf41aa935aa037551a0be869f8e6228.
  PartialTable.inside, detect and separate use the subterm
  argument through dead rows and the actual universalReduct
  result of C006. The model hypotheses include the abstraction
  rules, weakening and soundness for closed reduction. The bound
  says every sequence of closed terms repeats a value, including
  undefined. The reports list only propext, Classical.choice
  and Quot.sound. TwoValues.tables and actual test the size-two
  example with Ω and use no axioms.
* FiniteRows.lean, SHA-256
  ffcf658026a397688eb8ba2880a2f4c3e9b12b3919851f66f9991d3637a3defb.
  Checks the arithmetic, row separation, tag recurrence and
  beta fixedness in §4. The printed reports use at most propext
  and Quot.sound.
* SelingerRows.lean, SHA-256
  95dcf2abdd363784ab2b8b69ade100a7f6d1557178b4646afbb3684c8e3ae4bb.
  Checks the size-two table calculation for h,f and the second H
  of §3 and beta fixedness for arbitrary H. The printed reports
  use at most propext and Quot.sound.

No check assumes a converse from semantic fixedness to beta
fixedness. The partial model interpretation rule itself is the
cited external result. The application to observation contexts
uses the earlier ordinary proof in Delayed names. None of the
arguments prove that two different fixed points have to be
visible in a finite table. Can one separate them by an
interpretation with an infinite closed image that need only
admit decidable tests on the promised solutions?
