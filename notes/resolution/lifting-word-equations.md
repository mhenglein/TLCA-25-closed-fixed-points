# Removing the power without adding periodic solutions

24 December 2026. [Question on #150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8031867318).
Draft base d00d776. The spelling convention of
[Word stabilizers §1](word-stabilizers.md#1-normal-generators)
is part of the hypothesis. Use pure beta. The argument does
not require a finite group, a finite assignment table or a
finite fixed set.

## Obstacle and first test

The one-word test gives a power of F in a finite word form.
Solving that power alone can add solutions of other periods.
And even at a single step, two different rows of key labels
can give exactly the same word value through assignments.
We want a reduction on actual solutions with no assumption
on how F changes keys. First try to defeat an open comparison
by copying a label, putting it inside another label, or dropping
a component at a later power. Then check whether the resulting
equations can have spurious solutions at assigned keys.

## 1. Statement

Suppose **one** of the literal recursive calls J(t) of
[§6](word-stabilizers.md#6-the-visit-is-equivalent-to-coverage-of-all-fixed-points)
is a raw word, or equivalently that every closed fixed point
of F is a raw word. Take any closed F with this property.
There is an integer N ≥ 1 and a finite tuple map S, with
closed programs D (to tuples) and B (from tuples), such that

    F B = B S,              S D = D F,
    B D = Fᴺ,               D B = Sᴺ.                                  (1)

These are open beta equations, with independent variables for
the slots of a tuple. Composition acts from the right. With

    W(u) = Ω (λk.k 1 u)

as in the word construction, each row of S is either

* a projection onto a single input, or
* a closed context applied to the list W(u₁),…,W(uₘ).
  Here the context can use any argument any number of times.

There is **no cycle of projection rows**. In particular for
the fixed count we can eliminate all projections. This leaves
only a finite system

    uᵢ = Hᵢ(W(u₁),…,W(uᵣ))            (1 ≤ i ≤ r)                      (2)

with arbitrary closed programs Hᵢ. The case r = 0 has one
solution, the empty tuple. The correspondence counts *all*
solutions, including those with no distinguishing finite
observations. Before removing projections, (1) even gives a
bijection at each least period.

The group and its units no longer impose conditions to be solved
on the new variables. In particular a finite nonunique example
covered by the test would give one of the same size in the
form (2). We do not assert that every F is covered or that (2)
has been classified.

## 2. Choosing the slots

Call an expression in a finite list of free names **dependent**
if no reduct omits all those names. This is equivalent to not
being beta equal to any closed term, by confluence. If some
substitution for the names gives a dependent expression in
other names, the original expression was dependent.

By [the one-word test](word-stabilizers.md#6-the-visit-is-equivalent-to-coverage-of-all-fixed-points),
for some n ≥ 1 the expression Fⁿ(x) at free x is convertible
to a single word with all occurrences of x in the payloads
of its finite list of W letters. For every such payload q(x)
ask whether q(Fʲ x) ever loses x, allowing j = 0. If it does,
it agrees with the same closed value at **all later times** by
substitution. Choose one large time covering all the losses
and absorb it into n, giving N. This is an existence argument,
without a decision procedure for the losses.

Replace the lost payloads by closed representatives. Give
the other payloads separate indices from left to right, even
for repeated expressions. Thus at a fresh x we have

    Fᴺ(x) = B(D(x)),           D(x) = (d₁(x),…,dₘ(x)),                  (3)
    dᵢ(Fʲ x) needs x           for all j ≥ 0.

Here B(u) is one word with m distinguished letters W(uᵢ)
**each used exactly once** and all other letters closed. B is
applied to a tuple by simultaneous substitution in those slots.
We have spelled out B itself as an abstraction on a fresh final
b. If m = 0, Fᴺ is open constant, F has exactly one periodic
class and (1) holds using the empty tuple. Indeed the constant
is fixed, by evaluating Fᴺ⁺¹ in two ways. Assume m > 0 below.

Two observations about B will be needed.

**Ordered reading.** If the entries of u and v are all
dependent at their free names, then

    B(u) = B(v)      implies      uᵢ = vᵢ for every i.                  (4)

In the weight comparison in [§2](word-stabilizers.md#2-reading-the-gaps-between-unassigned-keys),
allow open label terms, taking b outside their free names.
Give any label not equal to an assigned closed input its own
symbol by beta class. In particular each dependent label
gets a symbol. The head stops and the induction on the
common reduct are unchanged. The fresh last argument is never
used in a label. At a comparison of rigid letters one compares
the labels at their actual free names. Thus the two lists of
unassigned symbols agree in order. Discard from each list the
symbols with closed representatives. This leaves exactly the
distinguished slots in order. No effectiveness of this last
operation is asserted. For (4) even the free-monoid component
of the original weight suffices.

**Finishing a given join.** If B(u) reduces to R, we can
continue R to a finished word reached on the B side by a
sequence of the *particular* full development and completion
passes of [§3](word-stabilizers.md#3-testing-one-input).
Indeed for a path of k parallel rounds the proof there starts
with one such pass and projects the remaining k−1 rounds
over it. Induction uses exactly k passes in total. In these
passes each displayed W(uᵢ) stays once on the spine, in order,
with its payload reduced. The templates take their final
operand exactly once, still as the tail of the word. No new
letters introduced by a pass depend on the names of u. We
will also use the following stronger spelling detail. These
very same passes can be run on B with arbitrary independent
new payloads, **skipping** the internal payload reductions at
the distinguished letters. Everything else in the resulting
word is identical. This follows step by step since there is
no head contraction across Ω and none of the control data use
the remaining state. One need not make full passes in this
last replay.

## 3. Lifting a single step

Join the two presentations, at free x,

    F(B(D(x)))   =   B(D(F x)).                                         (5)

Finish the join from the right side as just described. On that
side the final syntax therefore contains m distinguished letters

    W(qᵢ),         dᵢ(F x) →* qᵢ,

and every occurrence of x is inside one of their payloads.
Each qᵢ still contains x.

Follow on the left the marked **whole** letters W(dⱼ(x)) of
B(D(x)). A mark remains W(q) with q a reduct of dⱼ(x),
possibly under other binders. It cannot consume an operand,
and nothing inside the mark can use outside bindings. Its
occurrences may be copied or erased by exterior steps. These
disjoint marks account for **every** x on the left. Also
every surviving mark contains x, by the choice in (3).

At the common finished endpoint, each surviving mark is either
a whole distinguished W(qᵢ) or inside its payload qᵢ. To see
this, it must intersect a distinguished letter since it
contains x. A strict ancestor of that letter on the word spine
contains the free final b upon opening the outer binder, or is
the whole abstraction. Neither can be such a mark. Inside
W(qᵢ) no proper part containing x outside the payload can be
a mark. The pair is an abstraction, and its body has variable
head. This also handles the shift of names under the pair
binder. The mark carries no occurrence bound by it.

Replace each surviving left mark of origin j by W(vⱼ), using
independent fresh variables v. This is a reduct of F(B(v)).
Follow the exterior steps and skip the steps inside marks.
Reading the resulting distinguished payloads gives Sᵢ(v):

* If the mark was the whole letter, take vⱼ.
* Otherwise qᵢ with the indicated replacements is a context
  using just the W(vⱼ)'s. Every old x was covered. Multiple
  copies can come from the same origin. Nothing requires
  different contexts to use disjoint sets of indices.

By the last replay of §2 on the right, the replaced endpoint
is also a reduct of B(S(v)). Conversely specializing the vⱼ to
dⱼ(x) restores qᵢ up to beta, since the incoming marked
payloads were reducts of those very dⱼ(x). Hence openly

    F B = B S,                   S D = D F.                             (6)

The use of an **open** comparison at (5) is important. At a
closed input a surviving mark could be inside a supposedly
constant instruction. The choice of slots excludes that here.

## 4. Recovering the other composite

We know that

    B Sᴺ(v) = Fᴺ B(v) = B D B(v).

B need not be injective on arbitrary closed tuples. Instead
take v to be independent variables. Both tuples inside these
B's have only dependent entries. Indeed substituting D(x) at
a fresh x gives

    Sᴺ D(x) = D(Fᴺ x) = D B D(x),

using (6) on the left and (3) on the right. Every entry of
the middle tuple needs x by (3). A closed representative of
any original entry would have remained closed at this
substitution. Thus (4) applies and gives **Sᴺ = D B** openly.
Now the identity specializes to every tuple, even if an
assignment collapses some of the letters.

For any r ≥ 1, use the maps

    {x | Fʳ x = x}  ⇄  {v | Sʳ v = v},
           forward D,   backward F^(Nr−N) B.

Both land in the indicated sets by intertwining. In the two
orders their composites are F^(Nr) and S^(Nr), respectively,
hence identities on those sets. They intertwine the one-step
actions as well, so preserve the least period. For r = 1 the
inverse maps are just D and B.

## 5. Removing projection rows for the fixed count

Draw i → j when the selected formula for Sᵢ is vⱼ. A path
of length N would make the corresponding row of Sᴺ a free
variable. But in D B(v) every vⱼ occurs under a whole W,
and the same holds in every reduct by marking these disjoint
letters as in §3. No row can be equal to a free variable,
by confluence. Hence all paths terminate before length N.

Keep the rows without outgoing arrows. For each variable vᵢ,
let p(i) be the index of the terminal row reached by following
arrows, using p(i) = i there. Substitute vᵢ := uₚ₍ᵢ₎ in
the retained equations, renumbering their variables. This is
(2). Projection to those rows and expansion by p are inverse
on solutions. Empty tuples and repeated terminal rows cause no
exceptions. These last maps are claimed only for fixed points.

Any nonempty finite system (2) is itself an instance of the
original question. With ordinary Church tuples and selectors
πⱼ, return the whole tuple of right sides with uⱼ replaced by
z πⱼ, as a function of z. Every fixed z equals such a tuple,
each projection solves the corresponding equation, and every
solution tuple is fixed. The two maps are inverse on classes.
There is no appeal to eta or to a claim that arbitrary inputs
are tuples. This observation does not put every such system
back into the specified word representation.

## Checks and next question

Ordinary proof above, pending independent review. Two separate
Lean 4.33.1 tests from formal/ at d00d776, using lake env lean
--stdin on temporary sources outside the repository:

* WordShift.lean, SHA-256
  942ba4d2b1561cacc712b5237d043ecd5f78221baca6df3870a237a1fd8c914d.
  PASS. WordShift.generic checks the inference of the missing
  composite assuming the other equations, substitution laws,
  dependence and restricted cancellation. It uses no axioms.
  WordShift.returnMaps checks both inverses at positive r given
  the four equations, using propext.
* WordCut.lean, SHA-256
  5b5cb779cde3cd5cea5d8706eeebb4ef1823f26857f2726d80688b31a597897c.
  PASS. WordCut.mark checks on the actual term syntax that
  disjoint whole W edits in a W letter either replace it or
  edit its payload, accounting for weakening under the pair
  binder. Axioms propext and Quot.sound.

These tests do not establish the word passes, the tracking of
marks over a reduction or the full result in Lean. The next
question is whether a system (2) with two solutions always has
infinitely many. Even a single row can use its arguments within
arbitrary computations. The guard keeps the payload inert, but
does not keep the surrounding context from copying or dropping
the entire letter.
