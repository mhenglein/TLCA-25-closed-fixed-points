# A single return to a history forces a forward shift

Ordinary argument for [#152](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152).
Work on closed β-classes, with open equations only where indicated. For
**each** F we construct an injection H with the same periodic action up to
bijection, including the exact fixed count. Write I∞ for the intersection of
the images of Hⁿ. It consists of points with complete histories since H is
injective. Call a point periodic if some positive iterate fixes it.

There are a fixed b and computable histories hᵢ(u), one per natural u, with
H hᵢ₊₁(u) = hᵢ(u). All entries are different, nonperiodic and outside b.
Let T be any closed program of positive finite arity sending **some** tuple
of periodic points to a periodic point. Allow arbitrary constants in T.
Suppose one evaluation on entries and copies of b gives an entry

    T(c₁,…,cₘ) = hⱼ(v).                                                  (1)

Then there is an input r with cᵣ = hᵢ(v), **i ≥ j**. Put d = i−j. For
every tuple x from I∞ we have

    xᵣ nonperiodic and T(x) ∈ im H^(d+1)   ⇒   T(x) = Hᵈ xᵣ.             (2)

In particular the result cannot be periodic at such an input. Even two
isolated axis tests exclude every sufficiently deep mixed result on two
nonperiodic inputs, **including equal inputs**, as shown below. If T sends
all of I∞ᵐ into I∞ then T equals that one shifted projection on **all** of
I∞ᵐ, including the periodic tuples.

Thus even an observer chosen after seeing one history cannot undo a single
step there and still send any periodic point to a periodic point. This goes
beyond the [label test](route-c-temporal.md) on this presentation. Unlike
[Cross readings §7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/cross-readings.md#7-a-test-using-a-formal-fixed-input)
there is no required proof on a formal fixed constant.

## Restricting the list

Use the [five-argument list J](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/finite-without-return.md#2-normal-generators)
and the [pair construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/cross-readings.md#1-the-presentation-and-its-count)

    H x = ⟨F(π₁ x), J x⟩,     ⟨u,v⟩ = λp.p u v,     π₁ x = x (λu v.u).

Print all pairs of H-periodic terms with equal first projections, on finite
proofs. Besides these print **only** the diagonals at Ω and Ω I, with
I = λx.x and Ω = (λx.x x)(λx.x x). Use Ω as the diagonal fallback.
As in that construction use numerical self-reference on the printing index.
Validating a finite proof on the literal installed texts needs no evaluation
of the printer. Both special diagonals occur on the first side of the list.

Linked inputs have equal J images and the same first projection, hence equal
H images. For two periodic inputs iterate to a common positive return to see
that they already agree. Thus J and H are injective by the list kernel.
Projection intertwines H and F and is injective on periodic points by the
same print test. For Fⁿ y = y, n positive, take z fixed by
t ↦ π₂(Hⁿ ⟨y,t⟩). Then ⟨y,z⟩ is Hⁿ-fixed, proving surjectivity.

A layer is a pair with arbitrary left field and a right field λa.(finished
forest at level zero), with any payloads, possibly using enclosing names.
Follow any wrapper a U in the forest to U. On a term equal to H y the
chosen payload equals y or a print. Indeed join to the literal pair, complete
the forest and keep the selected wrapper. The finished-forest comparison
keeps every old wrapper once. On the literal side there is one old y and
only prints elsewhere. This works under the binders with their names free.

Thus from a periodic point every finite such path ends at another periodic
point or at Ω or Ω I. The latter have no further layer. From Hⁿ y at
length n there is just the additional possibility y. These statements
would fail with unrestricted diagonal prints.

## A closed probe and a replay

Use the [clean waiting terms](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/binder-return.md#a-waiting-program-with-a-specified-failure-path)
and take b from [Joint seeds §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/joint-seeds.md#1-two-kinds-of-marked-terms)
for H. In its notation the literal seed Z = V V in b unfolds to λp f.f b.
For permanent waits wᵤ use pairwise inequivalent indices. Their cofinal
stages are B B C numeral, where B = λd c n.c I c n d and C is normal.
A stage has just the B B redex, no proper closed zero (a term without a
binder reduct), and no Z. Such waits differ from Ω and Ω I, whose only
steps return themselves.

Suppose at some positive kₜ and l that T applied to inputs H^kₜ wᵤ
and b gives Hˡ wᵥ. Join and complete the l target layers down their old
wrappers, advancing the final wait to a clean stage. This uses cofinal
completion outside the selected payload, then reduction inside it. Track
the following marks on the T side.

* Expand each positive iterate into nested literal pairs with left fields
  Fʲ(π₁ wᵤ). Mark the supplied waits by input position, separately even
  for repeated indices. Each surviving copy remains a closed zero.
* In each supplied b mark just Z. At its own contraction retire the mark
  and mark only the successor Z one generation later. Use one free Yₜ per
  supplied b. For n greater than every generation used, replace the mark
  at generation g by λp f.f (H^(n−1−g) Yₜ). This reads the original b
  as Hⁿ Yₜ, by the open decoding law in Joint seeds.
* Replace surviving wait marks by a free Xₜ per input. In either case
  the changed endpoint equals the changed T evaluation openly. Internal
  wait steps disappear, seed steps use the decoding law, and all exterior
  substitutions copy or erase whole marks with fresh variables kept free.

On the chosen path through the finished layers, marks can occur in arbitrary
left fields or off-path payloads. They cannot affect the pair or forest
structure. Outside data, potentially divergent stages and tails contain
the free local receiver, proper prefixes reach a binder, and normal pieces
cannot contain marks. The only exterior redexes of a finished forest are
f₀ f₀ and g₀ f₀, neither Z. At the terminal itself no seed fits, and a
surviving wait can only occupy the whole clean stage.

**The terminal must be marked.** Otherwise specialize the changed inputs
to the periodic tuple in the hypothesis. Each has predecessors of the
required depth. This gives a path of length l from a periodic answer to
the same clean wait, excluded above. Thus the mark is from an input r
with the same index v. It cannot come through π₁ wᵥ since that wait keeps
its immediate argument λu v.u, whereas the terminal is a bare operand.
In particular π₁ Ω is Ω (λu v.u), different from Ω.

## Where the marked body lands

Use [body persistence and alignment](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/cross-readings.md#a-layer-cannot-be-removed)
on the input r. The terminal came through the kᵣ enclosing list bodies.
Each stays strictly above its surviving contents. A stage at any receiver
loops through the same five head contractions, never supplying a binder.
The old field is used only as a whole argument in a stage. Even when its
receiver consumes the child, the whole computation remains within that
proper field position. These facts apply also to copies under binders.

Each enclosing body must occupy a level-zero stage on the selected target
path. Here is the [arity check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/contractive-tails.md#3-tracking-an-application).
At head stops the stage has five through one arguments. A finished tail
application has six, and at three the last argument of the source is an
inert tail, whereas the base target tail ends in a numeral. Proper prefixes,
wrapper heads and binders have weak head forms. At five the index is still
convertible to zero, excluding all child stages. Hence there is at most
one such position per layer.

Let q be the layer of the outermost of these bodies, numbered from one.
After changing all inputs as above its term at that position is

    B₀(H^(kᵣ−1) Xᵣ) at receiver R,

up to open β, using B₀ for the literal root stage of J. Indeed when the
enclosing list binder is consumed its receiver is the supplied expression,
otherwise the local variable a. Record it with the changed marks and apply
all subsequent exterior substitutions to that record. The body equality
holds initially, and is preserved by internal replay and exterior copying
or substitution. The supplied child is independent of local names.
No contraction can use the body itself as a binder.

In fact R acts as a on a free argument. To see this even after replay,
compare the displayed stage with the changed finished forest at q.
Complete a join on the latter side. Head factorization on the former
forces whole five-step blocks and leaves a copy of its first generator
at R reducing to the literal normal generator at a. In its body at a
fresh index t this gives R E(t) = a E(t) on the first print expression.
At the two special indices R Ω = a Ω and R (Ω I) = a (Ω I).
Lift a reduction of R Ω to a Ω. The supplied Ω cannot disappear, since
then the second result would also be a Ω. It can only occupy the whole
last operand. Replay with a fresh variable z to get R z = a z. This is
the [receiver argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/cross-readings.md#the-first-matched-layer),
requiring no η rule. Since every use of the receiver in the stage is
applied, the right field at q equals J(H^(kᵣ−1) Xᵣ) openly.

In the original target this field equals J(H^(l−q) wᵥ), by preservation
of its old input. Restore the original waits and specialize every Yₜ to b.
Cancellation gives kᵣ−1 = l−q, since wᵥ is a zero and every H image is a
pair. Thus d = l−kᵣ = q−1 ≥ 0. We have obtained a **finite open certificate**.
On inputs H^kₜ Xₜ and Hⁿ Yₜ the T result has a path of d layers, then
a pair with the indicated J field. This certificate needs only an open
β proof against that syntax. The other fields are unrestricted.

Now supply any x in I∞ᵐ, using predecessors in the certificate. The final
pair has right field J(z) where H z = xᵣ. If T(x) = H^(d+1) y, the d
layers lead either to H y or to a print or periodic point. The two inert
prints are not pairs. A periodic point has right field J of its periodic
predecessor, impossible when xᵣ is nonperiodic, by injectivity. Hence
J(y) = J(z), giving (2).

## Turning the probe into histories

At stage s > 0 schedule one candidate proof of (1) on the actual history
texts with all levels strictly below s, together with the periodic input
and output proofs for T. Schedule all candidates fairly. The normal order
at every stage, including zero, is hₛ(u) = H hₛ₊₁(u). Each slot is a clean
wait using the numerical recursion theorem on all texts. It needs only its
own stage's test, never a decision on another slot's behavior.

For valid data search for the open certificate with kₜ = s−iₜ at each
history input, l = s−j, some n ≥ 1 and an input r with the required label
and d = iᵣ−j ≥ 0. Issue normal orders on success or invalid data.
Race equality of any two distinct stage indices u via finite β proofs,
replying to all at this stage with different normal numerals if that wins.
This second instruction cannot win by congruence.

If there were a first stage never issuing orders, all earlier stages would
have acted normally. Unfold to that stage to obtain precisely the test
with permanent distinct waits above. Its certificate would be found,
a contradiction. This proves the history equations and (2). Applying the
test to identity in both directions gives distinctness across labels and
levels, hence nonperiodicity by cancellation.

Finally suppose T preserves I∞. Fix arbitrary other coordinates there.
To extend the formula at a periodic r-input z, build a history y by the
same numerical self-reference. Search in stages for T(…,y₀,…) = Hᵈ y₀
or a positive period of y₀. Continue normally until a hit. On an equality
hit return a predecessor of z at the current depth so y₀ = z. On a period
hit return Ω at that depth, impossible by H cancellation. Permanent
continuation gives a nonperiodic y₀ in I∞, forcing the equality by (2).
Thus the equality holds at z too.

## Two isolated axis tests

Suppose T is binary with the periodic test above. Suppose at just one
entry u and just one entry v, possibly different, we have

    T(u,b) = Hᵈ u,       T(b,v) = Hᵉ v

with d,e nonnegative and u,v taken at levels at least d,e respectively.
Then for **all** nonperiodic x,y in I∞,

    T(x,y) is outside im H^(1+max(d,e)).

Take both open certificates. Each selects its sole history input.
Put m = max(d,e). Substitute deeper iterates so both expressions start
at T(Hᴺ X,Hᴺ Y) for the same N, chosen larger than both sets of input
depths plus m+1. The first shows a path of d layers to a pair with
right field J(H^(N−1) X). Open that field and follow the old slot,
then continue down old slots to length m+1. The endpoint is H^(N+d−m−1) X.
The second gives H^(N+e−m−1) Y at the same length.

Join openly, completing the two finite paths. In detail, at each level
finish the common right forest using cofinality from one side. The other
side must retain its chosen wrapper there too. At coincident wrappers
repeat on the common payload, and after a split complete the two remaining
paths separately. The endpoints cannot be at the same position since
specializing X,Y to Ω and Ω I separates them by H cancellation and
the fact that neither zero is a pair.

Now supply predecessors at depth N for x,y. The syntactically different
paths persist in this one finished tree even if x = y. Both terminals
are nonperiodic points in I∞. A point of im H^(m+1) can have at most
one such path of length m+1 in a given tree. Compare to its literal
iterate, completing along the two paths as above. Every departure from
the unique old route enters a print, and none can then end at such a
point. This proves the exclusion. No open unit law for T was assumed.

In particular let U consist of b and all the h entries, and suppose T
of any positive arity preserves U and fixes the all-b tuple at b. Then
on U it is constant b or a single nonnegative power of H on one coordinate.
Indeed certificates from any two hits must select the same coordinate.
Otherwise the same two-path argument applies at a tuple of all
nonperiodic entries, where the result is in U. The shift is then unique
by (2) at that tuple. Every row with the selected input different from b
now gives the shifted value by (2), and a hit with that input b would
have to select a different coordinate.

## Consequence for the absorption proposal

Take any other fixed a. At G = Hᵈ with d positive, assume the
[closed tests (66)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/universal-dec20.md#191-just-two-equalities)
in the weaker form L(b,z) = Hᵈ z for all closed z and L(a,b) = a.
The second test is already a periodic return. By (2) on the first axis,
for every nonperiodic x in I∞ we have

    L(a,x) ∈ im H^(d+1)   ⇒   L(a,x) = Hᵈ x.

Either way L(a,x) never becomes periodic, by H cancellation. Thus
C(z) = L(a,z) refutes (62) on **every** nonperiodic computable history
of H. Under finite nontrivial count the required axes are available
for some d by [tag collision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/universal-dec20.md#174-expressions-from-a-collision).
This rules out deriving that absorption principle from finite exhaustion
on the lift unless the finite case itself is impossible.

If also L(z,b) = Hᵈ z, the same argument excludes L(x,a) from periodic
points. There is even one N such that **every** auxiliary solution
y = L(x,y) lies outside im Hᴺ. Take N at least d+1 and the exponent n
on the second slot in the certificate at L(u,b) = Hᵈ u. If y were in
that image, supply its n-step predecessor in this certificate. The
proof of (2) only needs that many predecessors in the unselected slot.
It forces y = Hᵈ x, nonperiodic in I∞, contradicting the two-axis
exclusion at x,y. This argument alone says nothing about L(a,y)
for such a shallow y.

[Local checks](../experiments/route-c/predecessor.py) cover projection
errors, stage head arities, depth arithmetic and the rejected full-diagonal
variant. They do not verify the open replay. This test restricts programs
that return to a named history. It neither proves that arbitrary programs
do so nor transfers that restriction to the original presentation of F.
The exact fixed-point count problem remains open.
