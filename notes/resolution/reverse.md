# Which target is to be recovered?

25 December 2026. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8070076544).
Use pure beta and all closed fixed terms.

## 1. The order of the quantifiers

In [the one-class example](distance.md), write H(x) for
the inlined H₀(x) and d for the minimum in (1) there.
For every fixed target Y, there is a uniform finite bound
on d(H(X),Y) for all closed fixed X. Indeed one fresh
lookup of a chosen literal entry Y suffices, as in
[the rotation argument](shift.md#4-every-least-number-of-fresh-applications).

Could the bound even be independent of Y for a **single**
chosen X? Allow as many new applications as desired, chosen
after Y. Require all targets to be actual fixed calls with
normal halves, not just arbitrary expansions.

**No.** There is an explicit sequence Pₙ of such targets,
each unfolding to H(Pₙ), with the following property.
For every closed fixed X and every finite h there is a
computable threshold, given one fixedness comparison for X,
beyond which

    d(Hᵏ(X),Pₙ) > h           simultaneously for all k ≥ 0.        (1)

This includes all reducts of all those sources by monotonicity.
The operator is the very same one of [distance §2](distance.md#2-a-table-inside-a-list),
with the same complete enumeration. All the quantities in
(1) are finite. The proof of uniqueness there includes every
closed fixed term even if no finite observation separates it
from the chosen call.

**Route.** A reading at finite depth forces an upper bound
on the work needed for the inserted term to reach a field,
even if it started with no lambda at its head. One risk is
that a comparison can switch to an arbitrarily distant entry
with an arbitrarily expensive certificate. A second is that
the work classified as free in a lookup could advance the
inserted term at no charge. We first price a selector under
exactly that convention, then prove a prefix bound even with
a change of entry at each layer.

## 2. A selector with a price even after free work

Use Q as in [distance §3](distance.md#3-exhausting-the-fixed-class),
so Q is closed normal and Q I reduces to the literal operator.
Define

    D₀ = λd q a v w b.q I             Dₙ₊₁ = λx.x Dₙ
    Bₙ = λx.x Dₙ Q I (x x)            Pₙ = Bₙ Bₙ.

Each Bₙ is normal. Leaving the last argument untouched gives

    Pₙ → Bₙ Dₙ Q I Pₙ → Dₙ Dₙ Q I (Dₙ Dₙ) Q I Pₙ.
    Dⱼ₊₁ Dⱼ₊₁ → Dⱼ₊₁ Dⱼ → Dⱼ Dⱼ.

Use the second line n times on the first pair, then the
six supplies to D₀ restore Q I Pₙ. This reduces to H(Pₙ).
In particular all Pₙ belong to the same fixed class. P₀
is V from that example.

Charge one unit per parallel round and allow arbitrarily
many free contractions in between, even before the first
and after the last round. The two sides of a redex are
its lambda and its argument. As in [heights §3](heights.md#3-printing-without-opening-the-bottom),
a contraction is free if either side is the identity or
starts with two lambdas. For n ≥ 1 and any u,

    reaching Ω u from Pₙ requires at least 2n+1 units.               (2)

The first two displayed head steps are charged. Neither
side is the identity or starts with two lambdas. The same
holds for the next 2n−1 head steps, down to and including
D₁ D₁ → D₁ D₀. We make **no** charge for D₁ D₀ → D₀ D₀.
Before each charged step the head redex has two normal
sides. It cannot change by internal work. Every application
above it has an application as operator. Thus it can only
be carried intact or contracted once, with separate work
possible in the further arguments. Its newly exposed next
redex cannot fire that round. Until these steps are taken
the head lambda is never δ = λx.x x, so the expression
cannot have the shape Ω u. This proves (2).

**The last application.** For the specified Q the exact minimum
charge to reach some Ω u is **2n+2**, including n = 0. The first
paid step gives T Pₙ for T = Bₙ Dₙ Q I. To expose a lambda
on the left takes at least 2n more paid rounds by the same
prefix argument, with zero required by this estimate for n = 0.
The outer application must contract. Otherwise T would reach
Ω although T =β Q I is convertible to an abstraction.

That contraction cannot be free. Any abstraction on its left
is convertible to λz.Ω R, so it cannot be I or have two
initial binders. Any reduct on its right is convertible to
Ω applied to a list, so it cannot be an abstraction. These
conclusions use confluence and persistence of the indicated
shapes. A parallel round that first exposes a binder cannot
also use that new binder for this contraction. Thus one
further round is necessary.

For equality follow the displayed path. At n = 0 the step
using B₀ on D₀ is free. The six supplies to D₀ are free, the
last by its argument I. Supply I to Q and remove the identity
guards for free. Apply the restored operator to the unchanged
Pₙ for one last charge. There is no requirement to evaluate
the list.

## 3. Only a finite prefix can contribute

In a comparison of Z with H(Z), a left price p means
Z ⇒ᵖ W ←* H(Z) at a common reduct W. Idle rounds are
permitted. Fix any such price p for X. For the entries
xᵢ of the table take left prices pᵢ, using the checked
proof or the proof for V on rejection. These are computable.
When a proof compares against the applied abstraction,
use its inlined body instead by confluence, searching
for a join if necessary. One may simply search for a
comparison from scratch after computing the literal xᵢ.

For h ≥ 0 put

    bₕ = max({p} ∪ {pᵢ | i < h}).

We prove the precise bound for **any** reachable reading
of depth h, independent of the number k of initial fields.

    Hᵏ(X) →* a depth-h reading for Pₙ    implies
    2n+2 ≤ (h+1) bₕ,                 n ≥ 0.                         (3)

A reading is the actual nest of open fields in
[distance §4](distance.md#4-reading-a-literal-term).
During the argument allow its bottom to be any term
obtained from Pₙ at total charge c in the sense of §2.
Any further parallel round preserves the depth and adds
at most one to c, since the argument of an open field
stays in its one old wrapper and never interacts with its
surroundings. Free work preserves the depth at zero
additional charge. The **bottom** may change in both cases.

There are two moves.

1. If a bare fixed Z reaches such a reading, compare Z
   with H(Z) at left price b. The parallel rectangle
   gives a reduct of H(Z) in b rounds from the reading.
   Thus H(Z) reaches a reading at the same depth and
   the cost at the bottom rises by at most b. We will
   only need Z = X or a checked xᵢ.
2. Suppose H(Z) reaches a reading at depth r+1. At the
   old wrapper of its outermost field there is a closed
   depth-r reading. If this position came from the
   source's old token then Z reaches that reading. If
   it came from a print, project the free delivery over
   the history to this token, as in
   [distance §5](distance.md#5-preparing-finitely-many-entries-at-once).
   The prepared parameters are not used here. A front
   gives Hⁱ(xᵢ) reaching a depth-r reading at no extra
   charge to the bottom. A back gives the same conclusion
   with i = 0. In particular a switch does not require
   completing the rest of the history first.

Here is the induction allowing any number of switches.
Fix b ≥ bₕ. With remaining reading depth r ≤ h, source
Hˢ(Z) and expenditure c, maintain that either r < s or Z
itself has a comparison of left price at most b.
Initially this holds with s=k and Z=X.

If s=0, use move 1 to expose a field, spending at most
b. If s>0 a field is already exposed. At r=0 we have
reached the bottom from a field. Every field reduct has
the form Ω u. Hence 2n+2 ≤ c+b by the last application
argument in §2. At r>0 use move 2
and decrease r by one. Keeping the old input decreases
a positive s by one, or returns to Z if s was zero.
The maintained condition persists. Switching instead sets
s=i and Z=xᵢ. If i exceeds the remaining depth the condition
is immediate. Otherwise i ≤ r−1 < h so the choice of b
gives it. This handles a large print even if another switch
discards it before it reaches its own base. Induction gives
2n+2 ≤ c+(r+1)b at each starting state. Putting c=0 and
b=bₕ proves (3). For a reading at any smaller depth the
right side can only decrease. This proves (1).

If the k fresh fields are still k applications of the literal
abstraction, all can be inlined in a single parallel round.
Project a reading over this round, spending at most one unit
at the bottom. The earlier bound 2n < (h+1)bₕ thus holds even
for those sources.

## 4. Checks and limits

From `formal/` build
`lake build FrontierResearch.BohmSeed FrontierResearch.Directed.Budget`
and check the [two inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8070192714)
separately with
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
Lean 4.33.1 passed at 92aeb8577f55bb3d632ef7b443324027f44b1d02.

* `SelectorCost.cost` checks (2) on terms for every normal
  starting selector and normal Q. It includes arbitrary
  contractions in pending arguments. SHA-256
  `51c4bda7a55b7acefcc846c80c6d3c2c68018f839c826f7a6d098a1c21a57c2c`.
* `ReverseCost.bound` checks the left comparison on terms
  and the induction with an arbitrary initial s. It assumes
  the advancement of readings, the extraction alternatives
  and the threshold at depth zero. SHA-256
  `20b5ed5a6768c2deab60aade60c68da8112f5e9b5713aa2e9f7fe99a111d8364`.

From the root run `python3.12 experiments/resolution/reverse.py`
without optimization. Python 3.12.5 passed 41 selectors
and 1,296 combinations of budgets, depth and starting
exponent on three small tables. The direct head path with
a dummy decoder for λz.Ω z took 2n+12 steps, of which
2n+2 are charged. The first prediction missed the final
application of the restored operator. Bound (2) uses only
the earlier prefix. The script also checks that extra
identity supplies take steps without adding charges.
The [review](../../reviews/recovery.md) explains the
corrected terminal cases and the [additional Lean
input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8091062392) checking the last charge
and transfer to (3) under the specified hypotheses.

The result rules out an inference of a common bound for
varying targets even under uniqueness. A use of the
[collision criterion](shift.md) to prove infinitude must
still force failure for some **one** target at every fixed
number of fresh applications. This argument alone gives
no such target.
