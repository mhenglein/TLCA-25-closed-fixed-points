# Do reusable sets of tests suffice for coverage?

22 December 2026, #150. Base d558744. Continue [the test with two
components](charge-sets.md) at the same operator. The only possible
gain there is separation without a bound on the number of repetitions.
Try to defeat coverage using the moving datum of
[Repeated residuals §§5–7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/repeated-residuals.md#5-fixed-terms-with-an-advancing-datum).
That datum using a constant argument no longer gives the charges needed.
The first test is to generate all the new tests on a single projected
path. Then we need exclusion of an infinite stay at an approval,
plus the depth argument for an itinerary that keeps changing approvals.
A positive answer to both would rule out this entire separation rule,
even if alternate spellings of every fixed class are allowed. A failed
argument would leave the coverage question open.

## Statement

Take the one-list operator and the notation H_i,J_i,C of charge-sets.md.
Assume (2) there, allowing **infinite** J_i. Then the operator has
countably infinitely many closed fixed classes. In fact there is a
closed injection of the entire closed beta quotient into the fixed
classes. This is a conditional ordinary proof using the earlier
one-list display and residual lemmas specified below. No computation
of infinite test sets is assumed. The proof does not settle the
unrestricted schedule or the spectrum.

## 1. Which test to demand

For any set K of positive integers charge one for a beta contraction
e when C(e) meets K and zero otherwise. Use the height of
[Repeated residuals §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/repeated-residuals.md#2-a-price-carried-by-actual-residuals).
In detail all nodes start at zero. At a contraction pass the binder
height plus its charge to the result and all inserted operand roots
by maximum. Also carry the application height onto the result, and
the replaced variable height onto its replacement. Take the maximum
ever reached. Projection on residuals cannot increase price since
C can only decrease. The proof with disjoint steps, a body step and
an operand step is the same: a binder on a surviving redex keeps its
height when the surrounding redex contracts, including in all copies.
Concatenation costs at most the sum. A fixed finite path has a bound
independent of K, for instance the number of individual steps.

Put J(≤i) = ⋃_{t ≤ i} J_t. There are two cases.

* If the complements of J(≤i) are all infinite, take K_i to be the
  respective complements.
* Otherwise there is a positive k in none of the J_t. Indeed the
  complements decrease, are all nonempty by (2), and from some point
  are finite. Take K_i = {k} throughout.

We construct **one** closed datum d for the chosen case. Write
p(r) = ⟨I,r⟩ with ⟨x,y⟩ = λc.c x y. In either case d →* p(d). For each
i the following property holds with price for K_i. There is a function
f_i(n) tending to infinity such that for every j,n ≥ 0,

    p^j(d) →* V ←* p^(j+n)(d) implies left price ≥ f_i(n).             (3)

No bound on the right. All statements on p use literal insertion.

## 2. Two data

In the first case let 0 denote Scott zero, s the Scott successor,
and put

    W = λz q.z                 h(w) = λz q.w (λx.z) (s q) (s q)
    Λ = λl w.⟨w I 0, l l h(w)⟩           d = Λ Λ W.

Here h(W) →* W by reducing also (λx.z)(s q) under both binders.
This last redex is open on both sides and has every positive test
available. The first entry goes to I, proving d →* p(d). For (3)
strip the j common pairs and assume n positive. Project the path
out of d over n bare openings at the next tail, using only the two
controller applications at each opening. The nth left entry must
reach I: on the right the prefix of n pairs with literal I survives,
and these entries are already normal. On the left this gives a path
from h^(n−1)(W) I 0 to I at most the original price. Project over

    h^a(W) I 0 →* (λv_1 ... v_a.I) ā ... 1̄,        a = n−1.             (4)

Indeed the first opening inserts a binder on the first input, increases
the second input by one and puts that increased input to the right.
The next opening inserts a further binder and puts the next larger
input to the left of the earlier extra input. Finally W takes the
first argument. For a=0 this just gives I. Normalize the Scott
numerals before any of the final erasures. From that spelling the
only steps are exactly tests a down to 1 in order. The result height
at each passes to the next contracting binder. Thus f_i(n) may be
the number of elements of K_i strictly below n. When there are zero
extra pairs, the claim needs no charge.

In the second case let E_k = λv_1 ... v_k.I and let F_k in a spine
mean the k separate normal arguments k̄ ... 1̄. Put

    h(w) = λz.w E_k F_k z
    Λ = λl w.⟨w I, l l h(w)⟩             d = Λ Λ I.

Now h(I) reduces to I, using the last ordinary supply under the
binder. The same projection uses

    h^a(I) I →* I E_k F_k ... E_k F_k I

with a groups in one left-associated spine. Each group forces test k
once. The intervening supplies preserve the height on the chain:
each result is the next operator, including the identity delivering
the following E_k. Thus f_i(n) = max(n−1,0) works. This second case
is needed since a single missing test need not be large.

## 3. No displayed stationary route at an approval

Use the tag D₀, generators f,g and initial index t₀ of the literal
program in [the one-list notation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#1-a-tag-with-a-known-origin).
Keep the closed normal controller and the calls

    Y = λy r v h a.a D₀ (v f f g a t₀ (a (y y p(r) v h)) (v g f g a t₀))
    X_m(t) = Y Y p^m(d) I (Ω t)

with Ω = (λx.x x)(λx.x x) and t any closed term. The letter h here
is a bound variable. Four head supplies and the two identity guards
give B[X_(m+1)(t)]. Since d →* p(d), every X_m(t) is fixed. A
terminal of index m is any Y Y r I (Ω t') with p^m(d) →* r and
t →* t'. For fixed t allow displays of any depth l along chosen
wrappers to any such terminal, with the old continuation. The index
is part of the evidence. Write o=m−l for the offset.

The completion and data comparison in
[Repeated residuals §6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/repeated-residuals.md#6-comparing-finite-displays-at-a-common-route)
apply to each K_i. Here are the checks for these changes. The
new test argument k̄ cannot be Y, the datum, I or Ω t'. The datum
has a pair reduct with a bound head taking two operands below its
one binder, incompatible with either Scott constructor. The other
three exclusions follow from normal forms or absence of a binder.
The two guard operators I cannot be the erasing operators in (1)
of charge-sets.md. So the indicated opening is free. The generator
steps are free by the bound-head and stage tests in §3 there, using
the same erasing operators as before. In particular supplying all
remaining arguments of a partial generator with I leaves an endlessly
repeating stage head, in contrast to any erasing operator now tested.
Exterior indices normalize with spine-numeral operators, also excluded.

From a reduct of a terminal or a displayed endpoint one may therefore
finish for free on its transported route with the same offset. At an
activated Y Y mark the unique next y y. A finite path can have fired
only finitely many generations, and the prescribed opening reduces
that remaining number. It leaves the next mark inside its old
wrapper. A step at any of the marked units is just that activation
since Y is normal. The data are only passed whole or under p.
At an application endpoint of terminal form the four-operand head
stop forces the unactivated case. Every later pre-binder stop has
fewer operands with a binder at the head. Otherwise take the forced
opening and proceed through its old wrapper. In a field the bare
waves and exact reading of its surviving old wrappers apply as before.
Thus from a display at l,m to another at l' on this same infinite route
one gets a path on the datum from p^(l'−l)(r) to the final datum, no
more expensive than the given path, and the tag can only reduce.

In particular fix one display path at x of offset o₀ and fixed datum
path p^m(d) →* r of price b₀. Any other path at x to a display of
offset o on the same route has price at least

    f_i(o−o₀) − b₀,                     o ≥ o₀.                       (5)

Join the paths by the residual square, finish for free on the first
route, and read the datum at final depth l'. From the first side
prepend the datum path inside the extra pairs, hence start from
p^(o₀+l')(d). The second side gives a reduction from p^(o+l')(d)
to the very same datum. Apply (3).

At any successful approval i the specified repeated choice α cannot
be a displayed route at x_i. Otherwise take a display on it. Project
against a_i, complete the field and the transported display, and
restrict to the indicated old wrapper. Prepend b_i. The resulting
path at x_i still follows α by its defining transport, has offset one
larger, and has price for K_i at most that of the previous path.
Indeed b_i costs zero since K_i misses J_i. No expense bound is
needed for a_i. In this calculation use bare waves on the exposure
side and the free completion on the other side. Even if the display
had depth zero, reading a finished field forces its controller opening
and hence the old choice with the increased datum. Iteration now
contradicts (5). In particular this rules out permanent agreement on
**any** displayed route at the approval. There is no assumption that
the chosen spelling is the displayed terminal itself.

## 4. Why the incoming path must fire for this terminal too

Fix t. The terminal need not be decidable. We only need a finite
display to initiate the argument. We check the transfer of
[Carried activations §§1–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/carried-activations.md#2-the-incoming-path)
here, since the argument there uses a different terminal.

* Any display extends canonically one field at a time. Projection
  through one parallel round increases depth by at most one. Inside
  a terminal the round can work in the datum and tag and may also
  fire Y Y. The next self-application is new. Complete the one
  opening in the latter case. Existing fields use the same persistent
  wrappers and exterior completions.
* Normalizing disjoint normalizable subterms adds at most three to
  the depth. Use the [box projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/normal-inputs.md#1-a-projection-for-any-literal-target)
  and the [generation proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/nested-cuts.md#3-the-terminal-in-a-normalization)
  at the marked Y Y. Its halves are normal. The new marked y y is
  under the waiting binders, formed from the two occurrences of y
  with the original right half. No other step changes those two
  halves. An original block on the operator prevents the first
  application. A root block on the right half or a block on one
  of the two occurrences in the left body can affect the next two
  applications. Thereafter the two occurrences inside the original
  right half recur. If four applications are possible they can
  continue indefinitely, with the same operator unblocked. Extra
  boxes enclosing the entire self-application are harmless internally.
  In this last case an internal normal form would have no mark. Erase
  boxes, replacing a generation beyond all those fired by a fresh z,
  and earlier generations by the corresponding unfolded bodies with
  that replacement inside. The path replays with marked contractions
  identities. If the cutoff is j, the other reduction reaches
  B^j[z p^j(r) I (Ω t')]. The fresh head persists on that old route
  and cannot join a term without z. In the blocked case perform the
  replacement at the first blocked generation j ≤ 3 instead. Every
  remaining mark is at that generation. Join the open normal-form
  erasure to the displayed B^j expression. On the old path the
  z-headed call retains its three arguments with work allowed in the
  datum and tag. Restore Y Y, leaving it unactivated. This is a
  terminal of index m+j at depth j. The old wrappers and additive
  transport at earlier fields are as in the cited proof. In particular
  we need no normalization of an arbitrary unboxed datum or tag.
* The S opening is the one in Carried activations §3. It cannot reach
  a terminal before the first field because the final operand is I,
  not Ω t'. The same last-operand exclusion works for a waiting
  decoder M I. An old call at S therefore spends one choice on a
  display, as does a literal B. With the guarded preparation of
  charge-sets.md the cost for comparing a decoder to its literal
  output is still at most five choices by the previous two points.

Here are the depth and path details. If some raw displays, take
the minimum such depth h. Writing δ for minimum depth, the same
ten initial literal fields give

    5 + min_i (N_i + δ(x_i)) ≤ h ≤ 10 + min_i (N_i + δ(x_i)),
    δ(S) = 1+h.

Include defaults in the minimum. At a minimum raw the first ten old
wrappers are compulsory since a fresh choice costs at least 1+h.
Normalizing M and decoding leaves depth at most h−5. The N_i old
choices are compulsory by the same reasoning. This also starts an
itinerary at a successful input. Indeed an arrival at S cannot
attain that bound. The upper bound and equality at S follow by
selecting the indicated wrappers directly.

Now follow the transported display on the same route. At an approval
use the indicated wrapper until taking another, which must happen by
§3. Prepend the right path out of the selected raw or old input on
each move. Each finite move leaves a display by §3. At a raw use
its ten literal fields and the prescribed decoder, then its literal
padding, restarting at any fresh choice. Old choices at S decrease
the remaining depth until an exit. From a raw arrival of depth u the
next successful input is reached with D = N_i + d ≤ u−5, where d is
the minimum depth on its particular route. Indeed a fresh departure
during the ten fields spends at least one choice. After the ten,
even with the decoding loss, at least five net choices have been
spent. Any departure from the padding or via S starts another raw
strictly lower. This proves termination between approvals and gives
an infinite succession of visits.

At a visit with no later smaller D start the incoming comparisons
with the empty path. As in the firing lemma, a first absent choice
at step l gives a raw display of depth at most max(0,d−l)+3. One
extends to max(d,l), descends with zero loss at earlier present
choices, and normalizes the exterior at the missing one. The early
cut calculation uses only the list and the three-choice bound just
checked. The next D would be smaller. At a decoder after l choices
one has l ≥ 10. If the incoming path has not fired, extend the display
to l+e with e=max(1,d−l). The early spelling of remaining depth e
reduces to M' I with M →* M'. Factor at this application stop.
Any path to the field binder has to pass its weak head prefix.
Normalize the two pieces there to A_Y and I and decode in two rounds.
This leaves depth at most e+5, following the required route because the
labelled normal form of M is unique. The next D is at most e+5, again
strictly smaller (N_i ≥ 10). At a terminal of depth zero this argument
uses the canonical extension, not recognition of a special literal
syntax by an algorithm. This proves the claimed firing property.

## 5. Conclusion

A display from any raw would now contradict (2) exactly as in
charge-sets.md. Start at a suffix minimum with a later address at
least its own, and stop at the first such later address. All the
guard tests there must be paid by projections of the right restrictions
up to its address. No such display exists, for any tag t.

Finally take a common reduct of X_0(t) and X_0(u) if one exists.
Continue from the first side to a display by §3. Read the other side
to that very endpoint by the forced openings and the list reading.
A first disagreement of old wrappers would give a display from a
raw. Consequently all wrappers agree. At the terminal the four-operand
stop forces a common reduct of the tags, by persistence of Ω at the
operator of their last arguments. Thus t =β u. The converse follows by
congruence, and X_0(−) is closed definable. This proves the injection.

So even a single unavailable test in each entire initial union, with
no rate bound anywhere on the repetitions, is too strong a criterion
for a finite example. The set comparison does not imply a bound
specifically on *routes that reach P*. Can actual transfers to P be
bounded in a way that permits the transfers forced here?

## Checks and boundaries

External Charges.lean, SHA-256
0a65133e7f6ff01ab34feba16ef9b58399acc602ae90d7c2a7cd0b08eba49f58,
at d558744 in formal/ with Lean 4.33.1 and lake env lean --stdin.
Charges.self checks h(W) →* W under the binders. Charges.schedule
checks (4) for all a, using the descending Scott arguments, and
Charges.erasures checks reduction of the resulting left-associated
spine to I. All three report propext and Quot.sound. These are
forward reductions in FrontierResearch.Red. They do not check
necessity, residual costs, displays, or the full conditional proof.

The tests depend on using both components of the specific guards (1).
The ordinary proof of separation by (2) is independently consistent
with the infinite-count conclusion: the designated solutions remain
separate. No inference to activation gates on a different program
or to the count of an operator not satisfying (2) is intended.
