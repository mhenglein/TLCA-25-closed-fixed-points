# Which answers can recur at two of the test operators?

24 December 2026. [Question and scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8022569430).
Base cd783bb60318dee98e0e86a3bba2afd2c94b5731. Pure β, finite untyped terms.

**Question.** Can we replace the two separate inert tests of
[Canonical spectrum](canonical-spectrum.md) by tests on the **target
operators themselves**? The target is a finite count on the intersection
of the two periodicity promises with no supplied names for the answers,
every value actually attained by an ordinary fixed-point combinator.
Unlike the inert tests, an unfolding of either operator can now introduce
further computations chosen by the test. The gap to [TLCA 25](../../research/problem.md)
is the case of a solution which is periodic at just one operator.

**Route and tests.** Use two readings of one finite raw join, as in
[Fixed portfolios](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-portfolios.md).
Look for a common open term after putting holes at disagreements.
A positive display must erase *all* those holes. Demand a second join
at the short reading, use it for the two binder histories, and compare
the two fillings by shifting the same display. Check each potential
failure at the first incorrect approval, including a hole filled under
a binder, a mismatched slot on a print, a short reading that does not
literally come from the program, and a depth shift on the wrong side.
Finally test whether the same operators already have solutions outside
every such simultaneous representation.

## 1. Statement

Fix a computably enumerable W ⊆ ℕ. Take the normal halves pₙ and
Dₙ = pₙ pₙ of [Canonical spectrum §2](canonical-spectrum.md#2-a-family-with-a-visible-last-argument)
with K(X) = f X, and Yₙ = λf.Dₙ. Write Θ for Turing's combinator.
There is an effective sequence of closed operators Fⱼ, injective on
all closed β-classes, with the following property.

Let Y be **any** closed program. At two different indices j,l suppose

    Y Fⱼ =β Fⱼᵖ(Y Fⱼ),           Y Fₗ =β Fₗʳ(Y Fₗ),            p,r ≥ 1.    (1)

Iteration exponents may differ. There are no other tests. Write
M = Y (λu.f u) with f fresh. At each of these indices i,

    Y Fᵢ =β Yₙ Fᵢ    if M =β Dₙ for some n ∉ W,
    Y Fᵢ =β Θ Fᵢ     otherwise.                                           (2)

The values listed on the right are fixed and pairwise distinct at
each index. In particular **every value at either coordinate is attained
by an ordinary fixed-point combinator**. On the promise (1), given n ∉ W,
there is a uniform test of M =β Dₙ. If W is empty, the same computation
decides membership in the whole family and recovers n on success. A
known finite set of retained indices also gives a decision among all
answers. No test of membership in an arbitrary W is required.

Thus for each pair the count on this promise is 1 + |ℕ ∖ W|, both
coordinatewise and as a count of **pairs**. The answers are the same
if one tests at every index. In the language with just one new rigid
letter f, equate expressions whose two interpretations f := Fⱼ,Fₗ
agree coordinatewise by β. This is a c.e. λ-theory conservative on
the old language. On closed expressions of the extended language, f cancels
and has precisely these periodic classes, all fixed. No constants
representing special solutions have to be added to the language.
Contrast the [earlier construction with named answers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-portfolios.md#two-coordinates-give-an-enumerable-theory).

For **each** Fⱼ in ordinary λβ there are infinitely many more
closed fixed classes. If any Y hits any one of these at j, the
program Y cannot be periodic at even one other index. In particular
(1) cannot be inferred merely from fixedness at j. The quantifiers
allow Y to be chosen after reading all the program texts.

## 2. Operators and readings

We follow [Fixed portfolios §§1–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-portfolios.md#1-the-printers-and-their-certificates)
with different approvals. Use literal [C021](../../research/claims/C021.md)
lists Lⱼ with one binder, each with its own print program. Set

    τⱼ = λx.x⁽ʲ⁺¹⁾ x,          Zⱼ = Ω τⱼ,        [u] = λh.h u,
    Fⱼ = λx.Zⱼ (Lⱼ([x])).

Here τⱼ has j+1 nested unary applications. The Zⱼ's are rigid
apart from Ω stuttering and cannot supply a binder. Work at one
index and omit j where unambiguous. A term with just f available
as free letter is **prepared** if each f is the immediate operator
of some application f N. This property persists under β. Replacing
an arbitrary free f by λu.f u prepares the term. In particular
Y (λu.f u) is prepared. At F this does not change the answer,
since λu.F u reduces back to F by **β** with its binder renamed.
There is no assertion of an open η equation.

For a prepared term P install F by replacing f N recursively with
the literal Z (L([N*])), and otherwise proceeding structurally.
Use * for this installation. Thus P* =β P[F/f] and P* is an
actual reduct of that substitution. Allow additional free names
while working under binders. Every *already installed* application
can be marked, and any unmarked syntax can be left alone.

### Positions in a finite reduct

We use the following specific facts of
[the stage and tail argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-portfolios.md#positions-in-an-unfinished-list).

1. In a reduct of L([v]) with a fresh variable v the single old
   occurrence of v survives inside its pack. It is not examined.
   A step in a filling of that occurrence is independent of the
   surrounding work. It acquires no local names from the list.
2. In two histories of the **same raw reduct** of lists, the old
   packs occupy the same position, or each old pack is met by
   a reduct of a literal print in the other history. The level
   of this print at its introduction is at most the syntax size
   of the raw reduct, counting all nodes before any marks are read.

Briefly, a complete stage block moves the unique old wrapper with
free stage head c to the first child and installs a front print.
A back expansion adds an item with a back print. At a stop with the
last two operands separate one reads the c wrapper and tail separately.
At a pending final binder open it with a fresh name and descend into
its smaller body, retaining the tail separately. The immediate operator
distinguishes these two cases. At a tail split the item cannot acquire
an abstraction, so one compares the two children independently. A
terminal with operator still able to give a binder must expose its
split to meet such a tail. This is the induction at the actual
endpoint, not a claim that two arbitrary later completions have the
same positions. Entering a higher level requires a strict subterm
descent at a child. This proves the required level bound and allows
work under pending binders.

A marked Z D, with D reached this way from a list on a pack, reads
as f U, with U the reading of the surviving content of the original
pack. Recurse only into that content. Ignore the rest of the marked
region. At ordinary constructors the reading is structural. Then

* every reduction of P* gives an actual open reduction from P to
  the resulting reading,
* every reading of a further reduct is prepared, and ordinary free
  names of the chosen content are preserved, with no capture by
  intervening list binders.

Here the reading in the second assertion continues the given marks.
For the first, replay exterior steps, ignore list work and carry
steps in the surviving content recursively. Substitution copies or
discards whole marked regions, never using a marked term as an
abstraction. This can also be checked one step at a time with the
template on v. There is no step to account for at a boundary of
an unconsumed F since we installed only completed applications.
The lift, including the actual open reduction path, is effective
on supplied finite histories.

### What gets printed

At level q a successful check prints [Y Fⱼ] against [Θ Fⱼ], up
to the exact convention below. It requires the two certificates (1)
with one index j, in addition to the checks in §5. Failure uses
Θ on both sides. Use the [keyed program](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-templates.md#3-a-single-recursive-list)
with indices underneath two unused binders. More explicitly, choose
key(t) = λu v.t, strip(t) = t I I, and wrap the initial Church zero,
successor and constant-zero partner accordingly. Index zero is a
fallback. With the syntax of the other parameters fixed take

    E = Θ (λe r.[(decoder (strip r)) F(e)]),

F(e) being the literal operator using e as list program. Decode a
closed program at the index by a total finite trial followed by the
usual λ interpreter. Every finite trial has arbitrarily large
addresses. A partner decodes to Θ.

Before the pack is exposed the last argument is still the supplied
index up to reduction. At exposure its content is literally a program
applied to the literal F. Mark the body of this F on the parameter x,
reading the whole F as λx.f x. Therefore **any** pack reduct of a
print contains a closed term with a reading β-equal to Y (λx.f x)
for the selected Y, or to Θ (λx.f x) on the default. Factor at the
first abstraction to include earlier work below the head. This
property does not require the decoder itself to reduce to a particular
printed spelling, only open conversion of the content after reading.

### Consequences independent of the negative check

Every selected Y F has positive period. The printed link forces
F(Y F) =β F(Θ F) =β Θ F, hence Y F =β Θ F by its period.
Thus **both ends of every link are already β-equal**. Exactness
of C021 gives injectivity of the list on closed terms. Cancellation
at Z and the pack gives injectivity of F on all closed classes.
This uses no distinction yet between any proposed answers.

Every M of (1) is productive at free f. To see the first unary
head, take a reduct Zⱼ V of M* supplied by confluence with a
positive iterate. Read it. No completed mark fits inside Zⱼ.
Thus the open reduct either has form f U, or has literal operator
Zⱼ. In the second case the same open reduction at l would have
that operator still, whereas the period at l forces operator Zₗ,
impossible by rigidity. In the first case U has the same two
periods by injectivity at each index. Iterate. The same applies
to any prepared open term with these two period proofs on its
installations. In particular all the print readings just described
are productive.

## 3. Erasing disagreements

Fix n. Call a prepared term positive if it equals Dₙ by open β.
A display means reduction to fᵈ(Dₙ) for some d ≥ 0. By
[Canonical spectrum §2](canonical-spectrum.md#2-a-family-with-a-visible-last-argument)
positivity is equivalent to having some display. Here fᵈ always
means a prefix of d unary f's.

Suppose that every print at this index at levels at most s has
a productive nonpositive reading of its exposed content as in §2.
Consider any common raw term of size at most s with **two** readings
U,V, both productive, and suppose U is positive. We claim the following.

* There is a computable common syntax S obtained by putting fresh
  variables at disagreements, retaining every shared constructor
  and every shared cell. From **each** reading every display can
  be replayed on S at exactly its depth.
* Every path from S to a display replays as the very same exterior
  path on either filling. In particular V is positive. This assertion
  concerns paths, not just equality of the two minimum depths.

To form S descend at ordinary constructors on both sides. At a
mark on both sides having the same old position keep the f and
descend into the common raw content. At a mark only on one side,
or two marks with different old positions, put a hole at the
**whole** disagreement. These are all the cases. A hole in the
scope of surrounding binders may have fillings that refer to them.
A precise implementation uses fresh variable leaves for S and
carries the two fillings as annotations in their local scopes.
On β contraction transform their free references by the ordinary
substitution too. New copies may have different fillings. In
particular no claim that a single closed substitution makes U,V
out of S is required.

Every hole has an inert term on either side under all subsequent
exterior substitutions. It is f H on a marked side. On an unmarked
side it has the rigid literal operator Z, even after the reading
of its proper subterms, since there is no mark inside Z. Thus a
step outside the holes replays on S and on both fillings. A step
inside a hole can be dropped, with the reduced filling kept on
that side. In a substitution inside another hole retain only the
outermost hole, carrying the actual substituted terms inside it.
There is never an abstraction at a hole boundary. This proves the
exterior path assertion by induction on the steps. In particular
a path erasing all holes works with either filling without taking
a single internal step in any hole.

Prove the claim by induction on the common raw size. Take a display
from U. Project it to the exterior in this way. A surviving hole
can occur only as an f-headed subterm of fᵈ(Dₙ), since Z cannot
occur in this syntax. Its exact position is either fᵃ(Dₙ) with
a ≥ 1 or f(z z) inside one of the halves. In the latter case z
is bound **outside** this subterm.

1. For a disagreement of two marked positions, §2 says that
   the raw content of the first pack is also a print content
   from the other history. It is closed, with a productive
   nonpositive reading. Hence the first reading H of this
   content is also closed apart from f. It could not give z z,
   even after moving the whole f H under a new binder. In the
   prefix case it would give H →* fᵃ⁻¹(Dₙ). This makes H positive
   and productive. The raw content is a **strict subterm**, so
   comparing it with its print reading contradicts the induction
   hypothesis. This excludes every surviving disagreement of
   this kind.
2. In every remaining surviving hole the other filling has the
   literal operator Z. The exterior path gives a reduct of V
   with this replacement at each such disjoint site. In the
   literal display the prefix heads and the f in **both** halves
   are demanded in producing the first d+2 outputs. For the
   halves use the explicit reductions of Canonical spectrum §2,
   first using δ from the left copy and next from the right.
   Up to first demand those same head steps still apply. At that
   demand the rigid operator cannot expose f, contradicting
   productivity of V. Hence there is no surviving hole.

This proves replay on S and positivity of V. Now interchange U
and V at this same raw size, using just the already proved
smaller-size induction hypothesis. This proves the two claims.
The argument applies also to d = 0 and n = 0. Nothing was
inferred about an arbitrary raw term having **one** reading.

## 4. A bound obtained from the two raw comparisons

Here are the additional finite data required at level q for a trial
at j. Write p for its period at j. Require a specific raw join of
the two installations

    M* →* R ←* (fᵖ M)*,                    |R| < q.                       (3)

Lift its arms by §2, giving paths to the respective readings
T and fᵖ U. In particular we have

    M →* T,                 fᵖ M →* fᵖ U,      hence M →* U.              (4)

In the second arm the outer cells cannot be lost in the reading.
Compute U by the actual lift **on that arm**, stripping its p
initial cells. Require a further raw join

    U* →* Z' ←* (f²ᵖ U)*,                  |Z'| < q.                      (5)

Write A for the **open** path of the first arm after lifting.
These comparisons exist before any bound on q is imposed. Indeed
U is a reduct of M, so the second join follows from the same
positive period, doubled. Neither requires that M itself be periodic
at free f. We use the second comparison at U and not at M.

Give U distinct preorder numbers, operator first. Take h ≥ 1
bounding all contracted binder word sizes on A with the ordered
history rule of
[Canonical spectrum §3](canonical-spectrum.md#3-bounding-the-first-literal-return).
A maximum with 1 suffices. For a term t put r(t) equal to the
largest number of right application edges on any path. Use the
finite computable bound

    B = p max { r(t) | U → t in at most 2h individual β steps }.           (6)

**Bound.** Suppose M is positive and all prints at levels below q
have productive nonpositive readings. Then **U** has a display
of depth at most B.

In fact let d be the minimum display depth from U. The two readings
of (5) are productive since they are reducts of U and f²ᵖ U.
They have the same display depths by §3. Every display on the
second side must have depth at least d+2p by stripping the rigid
prefix from that open reduction. Thus the same lower bound holds
at the end of A.

Apply §3 also to (3). Its skeleton has the p initial cells of
the second reading. Indeed, a hole at any of their successive
roots would persist in a display from fᵖ U. The recursion forming
the skeleton keeps a common cell or shared constructor at every
other such root. Thus T = fᵖ V and the skeleton is fᵖ S for some
V,S. We now have

    M →* U,                  M →* fᵖ V,                             (7)

where U and V are the two fillings of S. Prefixing a depth d
display from U by p cells and replaying on the skeleton gives a
display **of depth d** from S by stripping those p cells. It
replays from U and V. Since any display from S works at U, d is
minimal on S too. Comparing T with fᵖ U directly would have lost
the shift in (7).

Choose this particular depth d path from S and replay at U.
Project A across that path at U by residual squares. The same
two openings as in Canonical spectrum §3 must start, since every
display at the end of A has depth at least d+2p. Thus both binder
words at the terminal of the depth d display have size at most h.
The calculation on S has **the same sizes**. Along this fixed
exterior path no hole supplies a binder, a variable being substituted
for, or a constructor on the terminal. The ordered words on the
exterior are identical up to renumbering. This follows stepwise
from the two prefix rules. Changes to the contents of holes do
not propagate to an exterior history.

Apply the operand repair of Canonical spectrum §3 **on S**. It
provides a path of at most 2h individual contractions to S' and
a display from there at depth d with the terminal operand edge
old. The entire path replays on both fillings. It erases every
hole since its endpoint on S has no hole variable. In particular
the corresponding U' is among the terms in (6) and r(S') ≤ r(U').

Append the two replays to (7), keep the outside p cells on the
long arm, and join in the additive labelling from M. Finish the
terminal openings and project the path to the final right binder
with unit widths in the first d+p cells as in Canonical spectrum
§3. At the two depth d displays the terminal operand edge carries
p on the short arm and zero on the long arm. It is old back to
the fillings of S'. Above that edge the path and widths are
identical in the common exterior, offset by the p outside units.
In particular projection does **not** enter either filling of
a hole. This follows at each reverse step since the projected
node is an exterior node of the same reverse step on the skeleton.
The node weights at the fillings need not be equal. We use equality
of weights only at the eventual common completion from M. A width
greater than p would cross its translate, hence

    d ≤ p r(S') ≤ p r(U') ≤ B.

This proves (6) with only the earlier prints assumed nonpositive.
No open period equation was used.

## 5. Approval, first error and decoding

Use the following finite trial in §2. Verify (1), (3) and (5), the
latter at the short tail extracted by (4). On U run the
[finite depth test](canonical-spectrum.md#4-deciding-the-shape-within-the-bound)
for the whole sequence D₀,D₁,… through B inclusive. It terminates:
U is productive by §2 and (4). For use inside a total numerical
controller one can simply require the full finite computation
trace, with a fallback on failure to verify it. Approve if there
was no hit, or if the recovered n has a supplied finite witness
of enumeration in W. Every trial, including its joins and traces,
can be repeated at arbitrarily large addresses. The bound B,
however large, is computed from the comparisons and not from
the new address.

This description is effective simultaneously for all j. Use
a proposed numerical program index for the entry selection
algorithm and the same universal interpreter at that index in
the literal decoder for each j. The finite text of the operator
at any index can then be computed without running the proposed
program. The checker uses only that text, supplied finite paths
and their marked reductions. It does not have to decide whether
a purported computation trace will finish by running the trace's
subject to completion. The recursion theorem on indices supplies
a single index implementing this checker on the actual texts,
as in [the earlier construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-portfolios.md#1-the-printers-and-their-certificates).

For any n ∉ W suppose there is a first level q at index j where
an accepted M is positive. Θ (λu.f u) is not positive: it reduces
to a head f with the recursive call still carrying the final
operand λu.f u, different from every pₙ. More explicitly write
Θ = H H with H = λh g.g(h h g). At the two stops with that
operand the operand differs. At the stop applying λu.f u to
the recursive call, the operator differs from both pₙ and δ.
It cannot meet a pending call of §2 of Canonical spectrum, and
two exposed heads would give a smaller join of the original
competitors. Thus all earlier prints, defaults included, have
productive nonpositive readings. By §4 there is a display at
U through depth B. The test must find n, and a W witness is
impossible. This refutes the first error. This reasoning does
not assume the closed answers distinct, or that a tested
expression has been classified before.

Now take any Y as in (1). Find joins (3) and (5) without a level
restriction and perform the finite computation at U. For **each**
n ∉ W,

    M =β Dₙ    iff    the computation returns n.                         (8)

Indeed the first-error proof removes the hypothesis about earlier
prints in §4 for each such n. Choose a level larger than both
raw sizes. The reverse implication just uses M →* U. No analogous
bound for all discarded indices is needed. In particular (8)
proves the decision assertions of §1, even if the two periods
are found by proof search under the promise.

If M is not equal to any retained Dₙ the trial either has no hit
or has a hit on an index in W, in which case there is a finite
enumeration witness. We can complete the trial at a sufficiently
large address. It follows that Y Fⱼ =β Θ Fⱼ. Perform the same
argument in the opposite order, using the period at l for the two
comparisons there. If M is instead equal to a retained Dₙ,
substitution gives both conclusions directly. In fact

    Y Fᵢ =β M[Fᵢ/f] =β Dₙ[Fᵢ/f] =β Yₙ Fᵢ.

This proves (2). For attainment, each Yₙ is an ordinary fixed-point
combinator and Yₙ (λu.f u) reduces to Dₙ by contracting the applications
of that abstraction inside its two halves. Θ supplies the default.
They have the required periods at **every** index.

For separation at just one i, suppose a retained Yₙ Fᵢ meets some
other Yₘ Fᵢ or Θ Fᵢ. Join Dₙ* with Dₘ* or with the installation of
Θ (λu.f u) at that index. Both readings at the common endpoint
are productive. The first is positive for n. By §3 at the size of
the endpoint, using the first-error result for n, the second is
positive too. This contradicts the separation at free f. Hence
the displayed count is exact. In the formulation with an extra
letter, a closed expression t using f is represented by λf.t, and
any Y in (1) is represented by the expression Y f. Equality in the
extension is given by the two β proofs on substitution. Substitution
commutes with renaming and filling the other variables, so this is
a c.e. congruence extending β, and the two substitutions do nothing
to old expressions. The exponents in (1) can also be replaced by
their common multiple.

## 6. A direct obstruction to dropping the second test

Fix j and again suppress its index. We give an independent exclusion
argument. It uses only productivity of **all** print readings, not
their approval decisions about Dₙ. As in
[Fixed portfolios §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-portfolios.md#1-the-printers-and-their-certificates)
form literal terms

    J = λd t.[Z (L(d d t))],     Vₐ = J J τₐ,     Xₐ = Z (L(Vₐ)).

Here L takes the payload as written. Each Vₐ reduces to [Xₐ], hence
Xₐ =β F Xₐ. Before exposing the pack an arbitrary reduct of Vₐ
has final argument τₐ. This follows by the two weak head steps and
exact weak head factorization. After exposure it is a pack whose
content descends from Xₐ. In particular, a pending Vₐ cannot meet
a pending print, whose final argument is convertible to an index
under two unused binders. The normal form of that index has at
least two leading abstractions and τₐ has just one. Different
pending V's cannot meet either.

Suppose a term of least size witnesses one of these two failures.

* It is a common reduct of Xₐ and Xᵦ for a ≠ b.
* It is a reduct of Xₐ and carries a productive reading in the
  sense of §2 on the same closed raw term.

In either case it has the form Z D. In the second case the reading
must have a completed mark at the root, since the literal Z cannot
be changed by reading below it and the open head must be productive.
The reading at the old content of this mark is itself productive.

Compare the two old positions in D. If unequal, the first Vₐ
meets a print. This forces an exposed pack on both sides. Its
content gives a smaller reduct of Xₐ with a productive reading
by §2, impossible. If equal, either Vₐ meets Vᵦ or it meets the
old pack of a completed mark. Again both are exposed. Stripping
the pack gives a strictly smaller witness of the corresponding
failure. The content is closed since it descends from Xₐ. This
excludes both failures at once.

Thus there are infinitely many additional classes at j, missed
even by all installations with productive readings. Indeed a
hypothetical conversion gives the second failure by confluence
and lifting. In particular if a **closed** program takes any such
value there, it fails every positive period at every other index
by the productivity consequence of (1). Constant programs show
that this phenomenon is realized.

## 7. Checks and scope

Ordinary proof above, dependent on the cited list, history and
factorization arguments. At the base named at the top, from
`formal/` ran `lake env lean --stdin < "$S/PairRead.lean"` with
Lean 4.33.1 on an external input of SHA-256
`5d5bb348c4734599ca550946d09c8831e515f009fa3da05169c093c27e15bd67`.
The questions were whether references to enclosing binders invalidate
the projection or replay in §3, and which way the depth inequality
runs in §4. This uses the finite syntax of `FrontierResearch` and
the strategy of [OpenLabels.Fill](../../formal/FrontierResearch/OpenLabels/Fill.lean),
allowing **open** fillings with distinct contents at each occurrence.
`PairRead.project` gives a sublist of the individual redex addresses
of a reduction, `replay` gives the same addresses in the other
direction. A filling is any application of a fixed variable to one
term or Ω applied to two terms. The latter even allows an arbitrary
first operand in place of τ. Exterior substitutions preserve the
fixed letters and leave hole variables as hole variables on the
skeleton. No axiom reported for either result. `delay` checks the
d+2p inequality for the actual reduction relation given the
transfer of displays and minimality, reporting only propext.
This test does not construct the list, prove the exclusion of
surviving holes or formalize the weighted histories.

The result gives an exact total count in the two-interpretation
extension and an exact count on (1) in ordinary λβ. It cannot
solve the unrestricted problem by treating the second test as
automatic, even for programs returning a fixed point at the first
test. The next question is whether a single actual fixed-point
equation can **force** representation by some program with the
second periodicity, with the representation allowed to depend
on the solution. Section 6 refutes this for the present operators
and all their pairs.
