# One fixed test restricts all later calls to arbitrary arguments

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7889318333) · [Problem](../research/problem.md) · [Fixed portfolios](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/fixed-portfolios.md)

**Claim (ordinary proof sketch).** There is a computable sequence of
closed triples (Fᵢ,Sᵢ,Pᵢ). Each Fᵢ is injective and has infinitely
many fixed classes, including the distinct Sᵢ and Pᵢ. Write

    Gᵢ(R) = λu.Fᵢ(R u),          Kᵢ = λu.Pᵢ.

Take any closed T, any i < j, and any closed R. Suppose

    X = T Fᵢ Sᵢ Kᵢ,        Y = T Fⱼ Sⱼ (Gⱼ(R))

are periodic under their respective operators (positive periods may
differ).

Then

    X ≠ Pᵢ  implies  Y = Sⱼ,
    X = Pᵢ  implies  Y = Fⱼᵈ (R (U Lⱼ R)).                           (1)

In the second case one positive d and one closed U work for every
later successful j,R, using Lⱼ = λx r.H(r,x) from the installed
syntax below. No extraction of Lⱼ from Fⱼ is assumed.
In particular if Y is fixed, cancellation gives
**Y = R (U Lⱼ R)**. Eventual repetition also suffices by injectivity.

Only one reference evaluation is tested. **All** later R are allowed,
even ones using the literal later program and its solutions. T may
call its last argument under binders and use the results to compute
further arguments. R need not give a fixed point at any other input.

There is also a test using only positive evidence. Instead of Kᵢ use
Gᵢ(A) where A z →* λr.r M₁ … Mₙ for fresh z and n ≠ 2. For
example take A = λz.I or λz r.r (z r). If X is periodic, every
later periodic answer is Sⱼ. This version works even on a sequence
built without the decision procedure below.

For example, let T take a term instead of a function by applying the
last argument to I. Test it at Pᵢ. For every later **arbitrary fixed**
y take R constant y. Whenever the later output is fixed it must be
Sⱼ or y, according to the earlier test. In particular a single
expression on F,S,P gives a third class on at most one row. The
fixed-menu conclusion alone is known from Fixed portfolios. The
extra conclusion here ranges over later argument programs chosen
independently of the earlier test.

All equations are finite λβ. I use the ordinary results of
[Universal §§23–24](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/universal-dec20.md#232-frames-and-old-positions)
at the linked revision. In particular the decision procedure in §24.3
is a dependency. Here are the details for varying its lists.

## Fields and names

Use [Meeting prefix §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/meeting-prefix.md#1-a-tag-with-a-known-origin).
Suppress i within one row. Write t₀ = λh.h I, s(t) = λh.t h I,
I = λx.x, and take the same fixed normal D on every row. With
generator names p,q free write

    G(r,t) = q p q r t
    H(r,x) = p p q r t₀ (r x) (G(r,t₀))
    B[x]   = λr.r D (H(r,x)).

Install normal generators

    f = λp q r t w v.p p q r t (r V) ((p p q r s(t) w (G(r,s(t)))) v)
    g = λp q r t.p p q r s(t) (r U) (G(r,s(t))) (G(r,t)).

Here V,U are the front and back instructions with p,q,t free.
They never depend on r. We require different f on different rows.
Now F = λx.B[x], S = Y₀ F where Y₀ k = L L I for L = λl v.k(l l v).
Take the literal S spelling with the call of F inlined in L.
Take P = D D Q with exactly the normal two-traversal code Q of
Meeting prefix for this installed pair. Thus S →* B[S], P →* B[P].
No special tags are added to D or Q.

Recall the field rules. Complete the six front and four back
contractions and normalize indices. In a finished field the old
wrapper r x persists once, moving to a child on each front at
its position. New wrappers carry reducts of raw instructions.
Opposite expansions give B[V] = B[U] at each address. When all
prints equal S, comparison at a common finished field makes F
injective. Coincident old positions compare their payloads. Otherwise
both meet prints and equal S. The same argument works under extra
free names. In particular H(r,x) = H(r,y) implies x = y even
when x,y contain r. Finish the join with r kept free. At the
old position of x the common wrapper is r z with x →* z. If
this position is old on both sides then y →* z. Otherwise z
comes from a print and at y's position the reverse comparison
gives y = S as well. No substitution for r is used.

## Two independent readings

Use open expressions z with two special letters h,b, occurring only
in **whole** expressions h x w and b u w. These may be inside other
arguments or have more arguments outside. At a row with chosen closed
program R read these expressions by literal insertion as H(w,x) and
H(w,R u), reading arguments recursively. Write zᵢ for the reading
with R understood. Other free names are allowed. Define

    F° = λx r.r D (h x r),       G° = λu r.r D (b u r).

These read as F and G(R). Choose R = λu.Pᵢ on the earlier row,
so G(R) = Kᵢ. Thus z = T F° (Y₀ F°) G° reads as X and Y respectively.
Open reduction preserves whole occurrences since neither special
head can contract. It replays after reading.

Say z continues forever if it can successively expose

    z →* λr.r D (h v r)

and repeat this with v, keeping all enclosing names free. The binder
at each level is fresh. This property is invariant under open β
by confluence at each finite depth because D is normal and the heads
are variables.

**Reading a finished result.** In a reduction from zᵢ mark whole
inserted H bodies as in [§23.3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/universal-dec20.md#233-lifting-the-input-bodies).
Each outer mark has an open reading h x w or b u w. Its initial
actual reading reduces to the part it now covers. A step inside
it just extends that reduction. Exterior steps act on open readings
and substitute in stored arguments as well, preserving their actual
reductions by substitution. No mark supplies a binder, since the
six-step head loop works at arbitrary w and x.

Store only maximal marks in the actual term. For an exterior redex
with operand N and open reading n, nᵢ →* N by reducing each of its
marks. For a surviving body mark with source M and current part C,

    Mᵢ[nᵢ/x] →* Mᵢ[N/x] →* C[N/x].

The first path reduces every inserted copy. The second substitutes
in the stored path. Choose binder names fresh for the stored
readings too. Copies outside marks retain their own witnesses,
and erased copies need none. This proves the projection separately
for each row, without matching steps between rows.

Suppose the result is a finished field. No mark can hide its outer
binder, r head, D or the normal generators. There are two possibilities.

* The entire stage after D is marked. Its source H(wᵢ,xᵢ) or
  H(wᵢ,R uᵢ) must be at a six-argument stop. At other stops fewer
  arguments remain, with a binder in operator position. At each
  six-argument stop the third argument still comes from wᵢ, so
  wᵢ →* r. Replaying this reduction with marks shows w →* r
  openly, since none fits in a variable. The open result is thus
  λr.r D (h x r) or λr.r D (b u r).
* Otherwise the open result has the same six-argument stage at its
  root after D, with literal f f g r t₀ and possibly changed
  arguments thereafter. Indeed every proper operator prefix before
  the sixth argument can reach a binder and so cannot be marked.

Two open results of the second kind at different rows are impossible.
A common reduct could be completed to a six-argument stop of one
of them. Factor the path from the other into head and internal
steps. Its own six-argument stops retain its own normal f at the
head. Indeed a full block changes f f g r t₀ w v to
f f g r t₀ w′ v′. Its new first two copies of f come intact from
the second copy before the block. Both are normal since t inside
the **abstraction f** is bound. Evaluating a print at t₀ can erase
a tag in w′ but does not specialize either of those copies. Thus
the literal normal f heads would have to agree. A second-kind
stage cannot join a variable head either, by the same infinite
loop. These arguments concern the root after D, without descending
into any of the modified arguments.

**Two-row test.** Suppose all prints on both rows equal their
respective defaults. Let zᵢ and zⱼ equal closed periodic points, with
R constant Pᵢ on row i. No separation is required on row j yet.
Join each with B at its unique periodic predecessor and finish
the fields.
Both projections start at the **same open z**. By open confluence
their results must join. Two literal stages cannot join, nor can
a literal stage join a letter. Thus both have a whole mark, with
the same head letter and convertible arguments. Use just one of
the two open paths and specialize it on **both** rows.
If this is b u r, reading at i gives Pᵢ. At j comparison to
the field on its predecessor gives R uⱼ equal to that predecessor
openly in r by wrapper comparison.

Otherwise z exposes the h case with some v. On either row the reading
of this common open reduction is λr.r D (H(r,vᵢ)) or its j counterpart.
Hence vᵢ and vⱼ equal their respective predecessors **openly in r**.
Repeat. After k such steps a b exit forces the initial value at i
to equal Pᵢ by fixedness of Pᵢ. At j the initial value is Fⱼᵏ⁺¹
applied to R uⱼ. Close all local names with I at the exit, legitimate
since the predecessor is a closed class. Otherwise z continues
forever. In particular zᵢ ≠ Pᵢ forces continuation.

Alternatively, use A from the positive test on row i. At a b exit
the same argument gives X = Fᵢᵏ⁺¹(A uᵢ) after closing the names.
Cancellation makes A uᵢ periodic. Yet substitution in the open
test gives head r with n arguments, and every positive iterate
has two. Both heads are rigid. One sample value of A would not
suffice here.

## Installing the rows

At j print on the front T Fⱼ Sⱼ (Gⱼ(R)) whenever a finite certificate gives

1. a positive period of that answer here,
2. a positive period of T Fᵢ Sᵢ Kᵢ at some i < j, together with a completed
   run of the earlier row's [§24.3 test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/universal-dec20.md#243-a-bit-on-the-periodic-promise)
   reporting inequality to Pᵢ.

Also allow in place of 2 a positive period at an earlier row i
with last argument Gᵢ(A) and a finite path for the open test on A.
To obtain the positive-only version
keep just this alternative and omit the §24.3 test throughout.

Use Sⱼ for all failed finite trials and all backs. Check finite
computations only. At each trial write Fⱼ,Sⱼ,Pⱼ from the proposed
index of this very program. This is syntax generation, including
the normal Q, without executing a trial. Use numerical recursion
with j as parameter, or generate each successive program from the
earlier ones. Every T,R and finite certificate gets an address.

The **literal** front at free p,q,t has form

    E(t) (λx r.r D (H(r,x))) (λu r.r D (H(r,N(t) u))).

E(t) returns λu v.T u (Y₀ u) v on success, otherwise λu v.Y₀ u.
N(t) returns R on success and I otherwise. Use the same default form on
the back. Both E,N are normal with head t before installation, by
guarding applications with t I as in [§24.1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/universal-dec20.md#241-literal-raw-prints).
Use a redundant outer t I (λw.E(t)) τⱼ on the front with distinct
normal numeral tags τⱼ. This keeps f distinct and does not affect
the computation at any numeral. At an unnormalized address term
the same conversions hold. These instructions are normal in the
generators and start inside the r wrappers.

For any successful front V of period m > 0, the link gives
Fⱼ V = Fⱼ Sⱼ. Therefore

    V = Fⱼᵐ V = Fⱼᵐ⁻¹(Fⱼ Sⱼ) = Sⱼ.

Backs and defaults already give Sⱼ. This proves equality for **all**
raw prints by forward application only. No injectivity, separation
or soundness of the negative test is used. Now apply injectivity
from field comparison.
Induct on j, assuming separation and the test for earlier rows.
The two-row test applies to every successful T. Consequently each
raw print, even before evaluating E, is the reading of a continuing
open expression. In this assertion replace the two H bodies by
h x r and b u r. The latter hides N(t), which may be any spelling
of R. Default expressions continue by the two-step unfolding of Y₀
and the definition of F°.

## Separation before using the decision procedure here

Use a display as in [§24.2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/universal-dec20.md#242-the-second-answer-and-whole-families-of-exact-period):
a forward reduction through finitely many finished fields, choosing
a wrapper at each and continuing in its payload to literal P or to

    W(y) = A A f g y,        A = λd p q y.B[d d p q y]

with B here at free p,q. We allow arbitrary y. No reading of a
continuing expression admits such a display. Include readings with
arbitrary terms hidden in the b marks.

Otherwise minimize the depth over all of these. At zero, no mark
can occur in P, since its subterms are normal or can reach binders.
For W only y could contain a mark for the same reason. Therefore
the exterior steps replay openly to P or W(y′). Each can open
to a field with a looping stage head, contradicting the free h
head of the continuing expression.

At positive depth the finished root must be a whole h mark by the
reading argument and confluence with the exposed h head. In its
stored h x w, x continues forever by that same confluence. The
selected payload therefore comes by reduction from the reading of
x or from a raw print. In detail, factor the marked reduction
from H(wⱼ,xⱼ) to the finished stage. Each front retains the old
wrapper once and each back supplies a printed wrapper. wⱼ →* r
cannot reach a binder, so a wrapper wⱼ Y reducing to r Y′ keeps
its application boundary and Y →* Y′. The stored reading witnesses
allow prepending these paths even if work inside an argument was
skipped. Both alternatives contradict minimality. No forward path
from an arbitrary spelling of P to literal P was assumed.

The literal S is continuing via Y₀ F°. Since the cofinal openings
of P extend any join to a display ending in P, this proves P ≠ S.
Likewise the cofinal W openings show W(y) ≠ S. For clarity, four
head steps give B[W(y)]. When comparing two W terms, continue a
join to the cofinal fields ending at W of a reduct of the second
label. Follow the other source down those fields. No chosen slot
can be a print by display exclusion. Only the initial four-argument
stop can lead to literal W, forcing a join of the labels. The
two-argument stop has g as first operand and cannot reach D D Q.
Thus W gives infinitely many other answers. This is the period-one
case of the cited comparison. Its cofinal waves use normal generators,
normal indices after completion and independent work inside printed
wrappers, all retained here.

For the full version run §24.3 separately at this row. Its depth bound (86) uses
the unchanged opening of D D Q, the same tag and the same forcing
prefix of the normal code. Its bounded walk uses that a P display
cannot come from a printed slot, since those equal S. These hypotheses
now hold. The test is uniform in the installed syntax and a period
proof. This closes the induction.

For (1), the first implication now follows by the print at j.
For the second, the two-row test applies even if X = Pᵢ. Infinite
continuation would give a display to Pᵢ by confluence and cofinality
at i, contrary to separation. The first b exit in the open expression
is unique up to β by confluence, including its depth k and argument
u under the k+1 binders. Put d = k+1. To form U, close those binders'
names in u by I and abstract over L,R, interpreting h as L and b
as λv r.L (R v) r. At Lⱼ these reproduce the required whole readings
by β. If there is no later success the uniform claim is vacuous.

[Bounded checks](../experiments/route-c/rows.py) exercise the head
stops of normal instruction shells, the marker arities under reduction
and the trigger on finite schedules. They do not verify the decision
procedure or prove the construction. The remaining question is whether
a procedure choosing guesses from the actual syntax can always find a
third class when two different answers are given.
