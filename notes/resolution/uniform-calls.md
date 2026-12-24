# A single input tests persistence under every substitution

24 December 2026. [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8019924281)
and #149. Base 67b163d. Finite lambda terms up to pure beta.
Take free variables literally, including under further binders
with the usual avoidance of capture.

## Question and test

For the [product approach](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-joins.md#2-from-finitely-many-idempotents-to-every-count)
a closed retraction onto a monoid with finitely many idempotents,
at least two, would give examples at **all** positive finite counts.
Its members need not all be idempotents. Can one force the same
literal recursive calls, at the same sites before substitution,
to survive in **every** member and after every nonconstant
observation? The aim is to rule out such a presentation by
finding just one observation with no such robust site.

First check a term that discards arbitrarily many operands. A
failure would be a call created from the inside of a substituted
term or a crossing step that can remove a call only at a different
input. Check the two projections in temporary Lean. Then try
the test at the squared elements, including noncommutative
products and elements reducing to binders. Compare with the
tree test and the product distance test. The question of
existence of the monoid and the unrestricted [count](../../research/problem.md)
are still open.

## 1. The input

Let

    d = λu w.u u,          L = d d.

Thus L → λw.L and L v →* L. Let the chosen literal call from
[Call histories §2](call-histories.md#2-pieces-and-reversible-proofs)
be

    U = P P,       P = λx.x D Q t (x x),       D = λd q a v w b.q I,

where t and Q are closed normal terms and Q I →* F. The
root of U is its only redex. When contracting a marked U,
transfer the mark to the last U in the result (P D Q t) U.
Use ordinary copying and erasing elsewhere. A marking is
**live** if no reduction can erase all its descendants.
Liveness is preserved and reflected along any reduction carrying
the marking, by the marked triangle there. A finite live
marking contains a live singleton. Indeed marks carried into
a common full development can be followed together, and a
finite union of zero pieces is zero.

Let T be any expression, with any list of distinct free names
to be filled. Use T(L) for filling **all** these names with L.
Additional parameters can be left alone.

**Theorem.** The following are equivalent.

1. Some reduct of T(L) admits a live occurrence of U.
2. Some reduct of T at free names admits **one occurrence** of U
   that is live after **every** simultaneous substitution for
   those names, even by open terms.
3. For each such substitution some reduct of the instance of T
   admits a live occurrence of U.

The choice of Q,F,t is fixed throughout. No finiteness
assumption is needed. Under 1 we can start 2 at **any**
reduct of T, by the isomorphism of piece algebras under beta
proofs applied after filling by L.

### Pulling a live occurrence out of L

A shell is L with any finite number of vacuous lambdas in
front. It has only the displayed L redex and contracts to a
shell. A shell with a leading lambda consumes any operand,
loses one lambda and is still a shell. Follow a reduction
of T(L) in parallel with a reduction of T using the following
relation.

* At a hidden position the open term has one of the chosen
  names as head, applied to zero or more arguments. The
  filled term has a shell there.
* Everywhere else the terms have matching syntax. Initially
  hide just the filled variables.

Steps in shells take no open step. A root contraction applying
a hidden lambda to an operand hides the enlarged spine on the
open side. All other steps correspond literally. In particular
at a common root contraction substitution preserves the relation,
as the hidden head is free and the shell is closed. This proves
the relation along the entire reduction.

No U straddles a shell, since its proper subterms are normal.
No U lies inside one, since its only redex would have to be
L, and P differs from d. So a live U at the end occurs also
in the corresponding open reduct R. R(L) can reduce to the
given endpoint while preserving this site exactly. At each
hidden position consume the arguments and generate the
prescribed number of lambdas. The site in R(L) is live.

### Why another filling cannot erase it

Suppose a reduction of R at another filling erases the selected
mark. Project back to R, now allowing **any** filled expression
at a hidden position with the specified free head in the open
term. This is the ordinary [mask argument](../../formal/FrontierResearch/BohmView.lean#L34),
with several names and the marks. A step within a hidden
position is ignored. A lambda supplied by such a position can
consume an operand, hiding the whole enlarged spine. Other
steps project literally. Track marks outside the hidden
positions on both sides. A U outside cannot straddle a hidden
position on the open side, because it is closed. Hidden open
positions retain their free heads, also after a substitution for
a bound name. Thus they cannot release an untracked descendant.

At the end every remaining open mark is inside a hidden spine.
Filling by L and consuming its operands removes **all** those
marks. This contradicts liveness in R(L) and proves 1 implies 2.
The other implications are immediate. The same second argument
works for losing a designated free name outside the list. If
any instantiation can lose it, the instance at L can do so.

## 2. Many disjoint histories chosen before filling

Suppose now that F has finite fixed count. For every m there is
one open source with the site in 2 and a single later open target
with **2^m reductions** from that source. Their descendant sets
from that same occurrence are pairwise disjoint, and remain
disjoint and live after every filling. Only the source and site
require condition 1. All the displacements use just the fixed
collision for this tag.

Indeed [the two arms](call-histories.md#3-moving-marks-and-leaving-others-alone)
give paths from U to a common term with disjoint transfers of
its initial mark. At any finite list of disjoint sites do these
paths simultaneously, either all first or all second. Different
sites stay separate and the two choices at one site have
disjoint descendants. At the next stage do the same at the union
of the sets for the paths so far. The sites are literal closed
U's. Hence the paths replay under every filling with precisely
these marks. Liveness at the source gives liveness at every
endpoint. In particular this needs no assumption that different
beta proofs act identically on later marks.

For simultaneous existence at several distinct normal tags one
can first find the robust site for one, then for a second starting
at the resulting reduct, and so on. Choose the **groups of
descendants** of earlier sites, which remain live for all
fillings. A single chosen descendant of such a group need not
work for all fillings. Different literal calls with normal proper
subterms cannot overlap.

## 3. Application to an entire retract

Let ρ be a closed retraction on closed beta classes with image M
a monoid. The product is represented on M by a closed term.
Use p(x,y) for multiplying ρx by ρy. Assume the idempotent set
is finite of size at least two. Write e for the identity. There
is an absorber 0 distinct from e. For completeness, choose
u(s) = u(s) s u(s) in M uniformly by self-application with
retraction. Then s u(s) and u(s) s are idempotents. Each is
constant in s by the range theorem after precomposition with ρ.
Call them a and b. For each s choose y = s y and z = z s in M
by the same method. Then s a = s y u(y) = a and b s = u(z) z s = b.
Thus b a = a = b as in [the product reduction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-joins.md#2-from-finitely-many-idempotents-to-every-count).

Take F = λx.p(x,x). Its closed fixed points are **exactly** the
idempotents of M. Let H be a closed program nonconstant on M^r,
for any positive arity r. Then the results of §§1-2 hold for

    T(z₁,...,zᵣ) = H(ρ z₁,...,ρ zᵣ)

with the same F, for **every** choice of normal tag and code.
In particular they hold for the retraction itself, for any
expression implementing the product after retracting, and
after any preprocessing giving a tuple in M, even if the
preprocessing itself is constant. For the last assertion one
can apply §1 again to the preprocessed expression. Only the
values of this expression need be specified on closed arguments.

To prove this, fix any m in M^r. If H(m) differs from H(0,...,0),
use

    A(v) = H(p(m₁,v),...,p(mᵣ,v)).

Its values at the two fixed points e and 0 differ, and A(e)
is H(m). Otherwise use a tuple n with H(n) different from
H(0,...,0) in the same formula, getting H(m) at 0. Thus **each**
H(m) has a nonzero piece by [the observation lemma](call-histories.md#when-the-pieces-exist).
Apply this at the tuple given by the L filling, and use §1.
Neither commutativity nor a restriction on abstraction reducts
appears in this proof. The argument works also with other
parameters abstracted before testing variation.

More generally, for any F with finite count, consider the least
compatible equivalence on closed terms identifying its fixed
points. Every member of a nonsingleton class is an endpoint
of a nontrivial contextual instance of one of these equations.
Indeed use the first unequal edge of a chain. It thus supplies
condition 1 whenever it is the value of T(L). This last argument
does not put every Fⁿ L into such a class.

## 4. Limits

This test excludes any nonconstant H with even one value on M
admitting no live calls. Even a free implementation of the
observation with all calls eventually under input heads fails
the test if that happens to all descendants of each finite
group together. The existence of calls in every filled term
alone would not say where to find common ones.

The remaining distinction is between surviving as a marked call
and causing a change of **beta class** under an edit. Here is a control for this distinction alone, without
the finite-count hypothesis. Use F = I, Q = I and t = I.
Then U has no abstraction reduct, since the weak head evaluation
returns to U. Put

    B x = λb.b x,        g = λr x.r r (λb.b x),        E = g g.

The displayed U in E U is live. Otherwise cutting the erased
history at a sufficiently large generation would make E(Iⁿ z)
lose z, by [the reading rule](call-histories.md#reading-a-disjoint-list).
But E z keeps z by the nonerasing lambda-I syntax, and confluence
transfers any such loss to it. Yet E U = E(B U) by unfolding E,
even though U and B U are **different** fixed points of I.
Consequently a designated replacement need not change the result.
See also the independent tests and the example
in [Product trees](product-trees.md).

Temporary Lean 4.33.1 test from formal/ with
`lake env lean --stdin < "$scratch/Sink.lean"`, SHA-256
`e53f746f312e2b1ac4caaa1a264d494fe45219a2899a53b4d91b3ab5d9810a2a`.
PASS for liftSink, projection through arbitrary parallel
reductions at one discharged name with precisely the shell
restriction, and minimalLoss, transfer of loss of a free name.
The axiom readback for the first lists propext, for the second
also Classical.choice and Quot.sound. The extra marking rule,
live-piece result and monoid argument above are ordinary proofs.
