# What changes when the new fixed point is a constant?

24 December 2026. [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8027134660).
Draft base 3211737. Finite untyped lambda terms modulo beta. An ordinary
class has a closed representative without extra symbols. A theory with
constants allows these symbols also in its closed terms. They are
unaffected by substitution for variables. An injection in a theory
means cancellation on all its closed terms.

## Question and results

The [Boolean extension criterion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/boolean-extensions.md#7-a-test-with-one-equation-and-a-positive-proof-search)
asks us to extend the theory on **ordinary** closed terms. Could we
start by adjoining a fresh fixed constant c of an injection H?
Try to break cancellation at two open inputs agreeing on every
ordinary substitution. Then check whether requiring cancellation
can supply a Boolean decision at c. If it can, even a fresh input
may have to be a mixture of the listed answers. If it cannot, the
remaining step is to realize the obstruction at an ordinary input.

1. For **any** F there is a closed H injective in beta with precisely
   the same periodic action up to a change of representatives. If
   F has two distinct fixed classes, H loses cancellation on adjoining
   c = H c. In fact it can lose cancellation even at a free variable.
2. More generally the lift can require **any computably enumerable
   collection of universally quantified implications between
   equations** valid on ordinary closed classes. They must hold
   wherever H cancels, even on substitutions by terms using new
   constants. No condition on the original F is needed for this.
3. For **every** H fixing two different ordinary classes, adjoin
   c = H c, then require cancellation if H is an injection. One
   can even add all equational consequences true separately at
   every ordinary fixed point. There is still no proof expressing
   c by a finite Boolean decision tree on ordinary leaves. In
   particular this holds for the H of 1 after the failed cancellation
   has been imposed.

These are ordinary proofs. Part 3 leaves a concrete obstacle to
using [the open equation](inverse-feedback.md#3-what-is-impossible-with-an-abstract-fixed-point-equation).
A proof for an ordinary term X can choose a program using the
**syntax** of X. A proof for c must work by substitution.

## 1. One rule, with an exact kernel

Fix closed programs d,A,B,p,q with d(A z) = d(B z) = z openly.
A rule is intended to identify A z with B z when p z = q z. We
first make no validity assumption. Use pairs ⟨a,b⟩ = λs.s a b,
projections L,R, and define

    N z      = ⟨⟨A z,p z⟩, N z⟩
    W x      = ⟨x, N(d x)⟩
    G⟨x,s⟩   = ⟨B(d x), ⟨⟨x,q(d x)⟩,s⟩⟩.

Use ordinary recursion for N. Define G on arbitrary inputs using
the projections. Set

    D = λr t.r r (G t),                 J x = D D (W x).

At every head stop of D D t the last argument is a G iterate of
t, and the operator is D D or λt.D D (G t). Factoring on both
sides of a common reduct, as in
[Open invariants §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/open-invariants.md#1-two-exact-invariants),
shows J x = J y in beta iff two iterates of W x and W y meet.
Different numbers of steps are allowed. The converse is by unrolling.

In beta this happens **exactly** if x = y, or, in either order,

    x = A z,               y = B z,               p z = q z.          (1)

Here z can always be taken to be d x. Thus this statement also
works at open x,y, with open witnesses. In fact G is injective on
pairs by the second output. Cancel the common number of steps.
For a first argument x, the d-value of the current first field
stays z = d x. If a positive number of steps from W x reaches W y,
then y = B z. The second field is again N z. Read backwards by
N's equation. Each new pair must be ⟨A z,p z⟩ and the tail must
again be N z. In particular the first pair put on the front was
⟨x,q z⟩, giving (1). Conversely a single step from W(A z) reaches
W(B z) under the stated premise. This last implication uses only
equations and holds in **any** theory, including with new constants.

Recording the whole earlier input is important. For example, just
remembering the most recent check could lose an initial wrong x
after an arbitrarily long sequence of successful checks.

## 2. One rule can represent a list with variables

A universal rule has finitely many variables t, finitely many
equational premises and one equational conclusion. Its terms may
include arbitrary ordinary closed programs. Validity here requires
the implication only at **ordinary closed substitutions**, and only
in beta. In the case of one rule, use z for the tuple of parameters,
recover the variables by projections, and pack the premises into
one equation p z = q z by pairing, using I = I if necessary.
Write u z = v z for the conclusion. Put

    A z = ⟨I,⟨z,u z⟩⟩,       B z = ⟨I,⟨z,v z⟩⟩,      d = L ∘ R.

This makes J injective on ordinary classes by (1), since validity
makes A z = B z on every successful check. Arbitrary z is allowed,
including z that is not a tuple. The projections still supply
ordinary arguments to the implication. Conversely, in any theory,
cancellation for J forces the implication by the last part of §1,
using the actual tuple and projecting.

For a c.e. list put an index in z as well. A total computable list
of rules suffices, by using finite tests and a trivial implication
wherever necessary. At a Church index n use ordinary lambda
computation on numerals and interpretation of closed syntax to
obtain the four functions checking and concluding the designated
rule on the remaining parameter tuple. For example the enumerator
prints code for the abstraction on that tuple, with the appropriate
projections for this arity already inserted. Evaluation of the
**closed function** at a genuine index suffices. Apply the result
to the tuple only afterwards. There is no need to quote any of
the parameters.

### Excluding other indices

Add the following three equations as extra premises. Here n denotes
the extracted index term, and f,x are fresh.

    n = λf x.n f x,         λx.n I x = I,
    λf x.n f (f x) = λf x.f (n f x).                                 (2)

The solutions in ordinary beta are exactly the Church numerals.
For necessity put t = n f x. The last two tests give

    t[f := I] = x,                    t[x := f x] = f t.

Use the number of weak head steps from the first left side to x.
If t has a weak head step, both substitutions preserve that step.
Continue with the result, decreasing the number by one. Otherwise
the second substitution cannot create a head step. By confluence
and weak head factorization the result of that substitution has
head f with exactly one argument. Thus t is x or f u, and in the
second case u[x := f x] = f u by cancellation of the variable.
The first substituted term now starts with I applied to u[f := I],
again costing one step. Induction gives t = fᵏ x. The first test
in (2) gives the actual numeral without eta. The converse is direct.

Hence unintended indices cannot cause any collision in (1) on the
original closed classes. In an enlarged theory use each actual
numeral separately, so only the easy direction of (2) is needed.

## 3. Preserve the count

Use a closed beta-injection C contractive for finite tuples on
ordinary classes as in
[Passive recursion §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/passive-recursion.md#1-a-classifier-that-contracts-in-every-theory).
This means that if tuples s,t become equal after adjoining

    C(h(s)) = C(h(t)) for every ordinary closed h,

to beta, then they already agree in beta. For any F put

    H x = ⟨F(L x), C(J x)⟩.

This is injective on ordinary classes. L intertwines H and F. For
each loop yᵢ₊₁ = F yᵢ of length k > 0, indices cyclic, solve

    wᵢ₊₁ = C(J⟨yᵢ,wᵢ⟩)

by a tuple fixed point. There is only one solution tuple. Any two
solutions agree after adjoining the C equations for those tuples,
since J applied to the appropriate pair is one of the permitted h.
Contractivity gives their original equality. Every point on an
H-loop is a pair because it is an output. Compare any two lifts of
one periodic point at a common multiple of their periods. This
proves bijection and preservation of all positive return times.
We only use this assertion on **ordinary classes in beta**.

Wherever H cancels, including with new constants, the premise of
(1) gives H(A z) = H(B z) by §1 and the common first projection.
Cancel H and project to obtain the conclusion. Thus all the universal
rules from §2 hold there. Contrast
[earlier ground rules](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/boolean-extensions.md#4-requiring-rules-by-cancellation-of-one-closed-term).
Printing an instance for every ordinary name does not in itself
give an instance at c.

## 4. A failure at a new fixed point

Use the classifier K of [C021](../../research/claims/C021.md)
with just the list of links

    ⟨T,m⟩ — ⟨D,m⟩                   for every ordinary closed m,

where T,D are the two binary projections, unrelated to D of §1.
Use this one universal rule without premises in §2,

    U z = V z,         U z = K⟨T,z⟩,        V z = K⟨D,z⟩.

It is valid on every ordinary closed substitution. Also U is
injective on ordinary classes by C021, since all links preserve
the second field. For the H of §3 we have H(A z) = H(B z) **openly**.

Suppose F has two distinct fixed classes. Then H does too. Take
a fresh constant c and only the extra equation c = H c. We have

    U c ≠ V c.

Here are details since this is an inequality in an enlarged theory.
Orient the extra equation as c → H c. The joint reduction with
beta is confluent. For instance add the option c ⇒ H c to parallel
beta, also retaining c ⇒ c. Parallel substitution still holds
because H is closed. In the diamond proof a peak at c joins at
H c if either side expanded. Other peaks use the usual parallel
application, binder and root arguments. A single parallel step
decomposes into ordinary steps, and the reflexive transitive
closures agree. In particular any conversion has a finite join.

Take literal classifier outputs as in
[Stages.outBody](../../formal/FrontierResearch/Stages.lean#L160).
Under the outside binder a, the sole input occurrence is in

    a ⟨T,c⟩     or     a ⟨D,c⟩.

On either side every occurrence of c in every reduct is still
beneath a copy of that entire expression, with c there allowed
to reduce. Indeed the displayed application cannot contract at
its head, and its argument is closed apart from the new symbol.
External steps may copy or erase a whole marked application but
cannot insert variables into the argument. Internal steps only
change the second field. In the body with a free, the closest
ancestor of any surviving c of form a M therefore has M a pair
with the indicated literal first field. No inner a can arise
inside M, since H is closed. A common reduct could contain no c,
by the incompatible first fields. Substituting either of the
two ordinary fixed classes for c would then give the very same
ordinary result on the U side, contrary to its injectivity.
This proves the inequality, without assuming the full classification
of K in a larger theory.

So the two H inputs A c and B c have different last fields and
are unequal. Cancellation already fails here. It also fails in
ordinary **open** beta at a variable z, since otherwise replacing
that variable by c would force the same equality. Taking F to be
the identity gives an unconditional example. The construction
does not depend on first finding a finite nonunique example.

## 5. Even requiring cancellation cannot give a Boolean expression

Now start with **any** ordinary H having two distinct ordinary fixed
classes. Let S be all equations with c that hold in ordinary beta
after replacing c by **each** ordinary fixed point of H. This is a
theory. If H is injective in beta, it cancels in S by testing each
substitution separately. So S contains in particular the consequences
of c = H c and cancellation. The same applies to the rules from
§2 if they are valid on ordinary closed substitutions.

Suppose e(c) is closed apart from c and

    λz.e(c) z z = I

in S. Then e(c) equals one specific projection already modulo
beta and c = H c alone. To see this take P = R R with
R = λr.H(r r). The equation holds in beta at c := P. By the
[diagonal test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/boolean-extensions.md#2-selectors-and-products)
e(P) has one of the two projections as its normal form.

For any normal form reached by an expression E(P), the same normal
form is reached by E(Hⁿ z) for some n and fresh z. Follow a finite
normal-order reduction of E(P), marking the inserted copies of P.
Each selected redex meeting a mark either uses the entire mark as
data or unfolds it at its root into H P, marking the new P. Normal
order never goes under that root first. No mark remains at the
normal form. Replace the original marks by Hⁿ z for n greater than
the total number of unfoldings. Replay all other contractions.
At an unfolding simply regard the current mark as H applied to
the mark one level shorter. The same unmarked endpoint results.
Apply this to e, substitute c for z and use c = H c repeatedly.

Consequently any finite decision tree with such binary choices
at its nodes and ordinary expressions **independent of c** as
leaves equals a single leaf. This applies also to choices using
the full syntax of the other nodes, provided the indicated
diagonal holds for each. If the tree equalled c in S, its one
leaf would represent every fixed point. This contradicts the two
different fixed classes. Even the intermediate theory obtained
by requiring H cancellation therefore cannot give a mixture.

There is a useful stronger observation about the example in §4.
The added universal identity forces U c = V c in the cancellative
closure. At the same time no decision tree in §5 can report even
a choice of ordinary leaf equal to c. Thus having the positive
test for membership in the entire ordinary list need not give
an ordinary representative, even though its classifier works
exactly on the original terms.

## Checks and next question

Lean 4.33.1 on draft 3211737, in formal/ with
`lake env lean --stdin` and temporary files outside the repository.

* RuleOrbit.lean, SHA-256
  `daa9bc660f5f13a7cfa6ff35ca96110ae1c811903f142961de143d6a93bc328a`.
  PASS. RuleOrbit.Packet.test checks the entire orbit test (1) on
  abstract pairs, assuming the two left projections, the repeated
  stream equation and injectivity of its cons. No axioms.
* NumeralCondition.lean, SHA-256
  `792af31764ff9bf44e7ef3d737509e9a259a332c4b253df524a4eef148e78201`.
  PASS. NumeralCondition.numeral checks the implication from the two
  open body equations in (2) to an iterate at distinct variables on
  the actual beta syntax, using weak head factorization. It reports
  propext and Quot.sound.

No check of the whole classifier, compiler or fresh theory is
claimed here. [Q001](../../research/questions/Q001.md) remains
open. For the Boolean criterion, can one arrange a single ordinary
X at which no decision proof is possible, despite that proof's
freedom to use a wait on the exact text of X? Section 5 rules out
a uniform term on an abstract input. It does not impose that
uniformity on proofs obtained separately on ordinary names.
