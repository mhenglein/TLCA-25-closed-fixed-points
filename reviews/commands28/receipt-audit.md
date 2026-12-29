# Hostile review of the moving threshold

[Claim](../../notes/commands28/price.md) · [Replay](../../notes/commands28/price-replay.md) · [Back to the new checks](ladder.md)

**Verdict.** No semantic counterexample survived these tests. The numerical worker and totality argument are ordinary. This review had the staged theorem and the literal compiler available after its initial plan. The references to StageCost and QueryCost are to exact earlier inputs in the [manifest](../../results/commands28/price/checksums.tsv). Their final versions are in [Moving](../../notes/commands28/Moving.md). The reviewer separately checked the two intermediate inputs with one Lean thread, strict warnings and -j1. Input hashes began aaa8f1cf and cabdd6da, final input b91c2345 and ordinary note 3637c4ef. In the formal definitions the score at stage r is s(r)+1. Threshold.cover constructs the object for Separation.escape.

The first plan proposed a distinct delay per record. The final bounded argument uses a single ceiling across all records and chooses each new escape above it. The terms printed can form a syntactically infinite list even when the schedule is bounded.

## Initial plan and tests

# Fastcounter plan — budget algorithms on an infinite injective row

## Question

Can a partial computable procedure, promised only that the input operator
has an infinite fixed set (and, in the hostile version, is injective on
closed beta-classes), return a valid left-round bound for a second fixed
class?  A witness is a spelling `y`, a term `T`, and a finite join

    y =>^k T <=* F y,

where only the left parallel-round budget `k` is bounded; the right path,
the spelling size, and `T` are unrestricted.  The question is whether a
finite returned bound can be forced to be wrong by a C025 classifier.

## Construction under test

Use the C025 classifier itself, with anchor `A = point F` / the direct
self-application for `F`.  At every numerical record `(s,p)`, simulate the
candidate partial budget procedure for `s` steps and inspect all finite
syntax/proof data available at that record.  Print an eligible fixed
spelling `y` against `A` only when the submitted left budget/proof passes;
otherwise print `A` against `A`.  Enumerate all `(s,p)` so every finite
runtime and proposed budget is eventually represented.  A normal delayed
C025 point of depth `H(p)` is chosen with `H(p) > p` (plus the fixed mixed
delivery constant), so every spelling of that class has left price greater
than the record budget, regardless of the right path or target size.

The non-halting branch prints only the fallback and is the base infinite,
injective C025 classifier.  If the procedure halts, the self-referential
record that sees its finite output still uses a delayed point whose price
exceeds that output.  The printer remains total and the assumed mixed-price
C025 escape theorem supplies infinitely many fixed classes outside the
finite/recorded print set.  Thus the promise is preserved in both branches,
while the returned bound is false.

## First falsifier

The first potential break is a spelling/target trick: perhaps one
representative of a delayed class has a cheap left join to some arbitrary
`T`, even though the canonical delayed term is expensive.  The test must
therefore establish a lower bound for *every* closed spelling `y` in the
class, every common target `T`, and unrestricted work on the right.  It
must also survive free two-binder delivery, copying/erasure under binders,
and the fact that the printer sees finite proof text rather than a
semantic class.

## Tests and stop rule

1. Re-read the C025 delay/escape theorem and verify its exact quantifiers,
   especially mixed free delivery and injectivity.
2. Derive the all-spellings lower bound from the delayed C025 source; test
   whether arbitrary targets or right-path work can bypass it.
3. Check the finite `(s,p)` enumeration and recursion-theorem diagonal
   timing, including a procedure that returns after a very large runtime or
   changes spelling.
4. Check preservation of the infinite/injective promise in the fallback,
   finite-hit, and infinitely-many-hit branches.
5. Try a hostile counterexample with free two-binder steps and an
   arbitrarily large target.  Stop at a proof, a concrete falsifier, or
   five variants blocked by the same missing hypothesis.

No repository, GitHub, branch, automation, or public record changes are
allowed.  Keep all notes and logs in this private directory.

---

# Fastcounter review variants

## Question under review

Let `K` be a partial computable procedure which, on every closed operator
that is injective on beta classes and has infinitely many closed fixed
classes, returns a finite left-round bound witnessing a second fixed class.
The witness may use any closed spelling `y` of that class, an arbitrary
closed target `T`, and an unrestricted right reduction:

    y =>^k T <=* F y.

The proposed C025 printer is staged. At stage `r` it prints every finite
receipt found at the advertised budget `s(r)` (with the anchor/default on
all other addresses). The schedule is a bounded simulation of an external
halting event, or of `K` itself.

## Falsification attempts

### 1. Canonical-delay-only lower bound

Rejected as insufficient. `Directed.Delay.spent` only charges the canonical
`point h F` on a path to a binder. A beta-class can have a spelling that has
already crossed the canonical delayed prefix. `notes/join-cost.md` §1 and
§5 explicitly warn that representatives can have different directed costs.
No proof should rely on every spelling being slow.

### 2. Arbitrary representative and target bypass

Discharged by the staged definition, conditional on its printer coverage.
`classAt F k x` is `exists y, Beta x y and receipt F k y`, where `receipt`
allows an arbitrary right target and unrestricted `Red`. `printed c k`
quantifies over *all* `y` with a fast receipt, not a selected spelling or a
size-bounded list. `exactMixed` proves

    classAt (classifier c) (k+1) x <-> Beta x (point (classifier c)).

Thus a cheap spelling cannot evade the collapse; the proof does not invoke
the delayed canonical spelling.

### 3. Mixed free/paid rounds

Discharged in the formal model. `Pulse false` admits a zero-price root
contraction only when its operand has two binders; `Pulse true` is the paid
ordinary parallel step. `Slow.spent`, `Threshold.cover`, `Threshold.collapse`
and `Threshold.greater` all compile in this model. The free delivery
assumption is explicit, not silently treated as an ordinary free beta step.

### 4. Bounded schedule versus the infinite promise

Discharged semantically by `Docket.bounded`: for any finite ceiling on
`s`, the C025 escape theorem yields an injective sequence of pairwise
inequivalent fixed points. `Docket.cancelStage` supplies injectivity from
the same printed-entry and anchor conditions. If `s` is unbounded,
`Docket.unbounded` instead yields `alone`, so the schedule switch is sharp.

### 5. Halting-stage query

Discharged at theorem level by `QueryCost.oneQuery`. Let `H(t)` mean that an
arbitrary machine halts at exactly stage `t`, and set

    s(r) = t  if the bounded simulation has seen that halt by stage r,
           0  otherwise.

This schedule is bounded whether the machine halts (by its halt time) or
diverges (by zero), so the constructed classifier is always on the promised
infinite/injective side. If `K` returns a bound `i`, its valid second-class
claim supplies `several (classifier c) i`; `Threshold.greater` then gives
`s(r)+1 < i` at every stage. Once `H(t)` occurs, a later stage has
`s(r)=t`, hence `t+1 < i`. Simulating the original machine for `i` steps
decides halting. This is a genuine decision procedure, not merely a
semidecision, because the oracle's finite output is a cutoff in both cases.

### 6. Complexity-degree readback

The associated index claim is consistent with the construction. Fixedness
of a named closed term is c.e.; two named fixed terms are inequivalent by a
co-c.e. condition, so "there are at least two fixed classes" is in Sigma-2.
For a decidable predicate `R(e,n,m)`, set the stage value to the least
`n <= r` passing all `m <= r`, or to `r+1` if none does. If some `n` passes
all `m`, the values are eventually bounded by that `n`; if none does, a
uniform ceiling would force one of the finitely many candidates below it to
pass every `m`, so the values are unbounded. `spectrum` therefore realizes
the Sigma-2 predicate as the infinite branch and its complement as the
singleton branch, while preserving injectivity. Since every closed operator
has at least one fixed class, the singleton index is the Pi-2 complement on
this promise. This degree statement is separate from the one-query halting
contradiction and does not claim a degree for Q001.

## Remaining implementation obligation

The first semantic files take `Docket c s` as a hypothesis. The newer
`Moving.src` supplies the ordinary delivery and installation layer: its
`Deliver.left/right/install` lemmas realize the required endpoint orientation,
and `Table`/`Worker` reduce self-reference to a total c.e. syntax table. The
remaining work is only to read back the numerical recursion/register compiler
carefully; no semantic counterexample survived these five tests.
