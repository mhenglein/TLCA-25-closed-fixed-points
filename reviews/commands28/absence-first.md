# First-step countertests and a withdrawn verdict

[Current review](absence.md) · [Proof](../../notes/commands28/absence.md) · [Replay](../../notes/commands28/absence-replay.md)

**Read this correction first.** The negative verdict below is withdrawn. It only supplies the start of a left arm. The target must also be a reduct of F applied to that same spelling. A receipt is a property of the whole diagram. The right reduction is unrestricted in that diagram. The proposed preloaded tag links use a different installation. The binder example uses a rigid closed control instead of the classifier. Its duplication fact concerns W = λx.x x, not an arbitrary normal half. The Lean inputs for these two checks are Admin and BindResidual. The primary argument does not assume an affine bound, a literal equality gate, or a permanent open shield for an arbitrary program.

The working records preserve the first probe and its correction, followed by a second set of attempts. Read the initial conclusions subject to the correction and to [the result for both concrete heads](../../notes/commands28/absence.md).

## First attempt, response and correction

# Single-call exception: adversarial check

## Question

Does the proposed one-event price rule survive arbitrary beta-equivalent
spellings when the candidate is `F x = Omega L(x)` and the protected
fixed spelling is `P = W W`, with `W` closed normal and `W W -> G P`?
There is no trailing protected field.  The strongest local admission rule
under test is:

> a beta redex may be free if at least one child has no closing substitution
> whose reduct is `W` (equivalently, for a joint version, the two children
> cannot be made `W` simultaneously).

The rule must be usable on reductions and residuals, not just on the chosen
literal spelling.  Deliveries and classifier projection are required to be
free on the left of a comparison.

## First falsifier

Try an administrative beta expansion of the protected class, such as
`(lambda q. P) R`, and then a delayed/duplicated self-application.  If its
root is admitted free while it reduces to `P`, the intended exclusion of the
`P` class is not beta-invariant.  If the rule rejects that expansion, identify
the additional residual/global condition and test whether a second
self-application can still evade it.

## Evidence and stop rule

Record an explicit finite beta path, the child reachability facts, and the
residual failure (or an ordinary proof that all spellings are blocked).
Then test the same point with a duplicated/erased occurrence and with a
closed zero substituted for an open supply.  Stop at a proof, a concrete
falsifier, or five variants failing at the same premise.  Lean, if used, is
stdin-only from the pinned formal tree; no repository files are changed.

---

# Single-call exception: verdict

## Result

**FALSIFIED.** The proposed local rule is not stable under beta-equivalent
spellings. Even with the strongest reading—admit a redex when at least one
child cannot be made `W` by any closing substitution, or when the two children
cannot be made `W` jointly—an administrative self-application gives a free
spelling of every suitable fixed class. Therefore this rule cannot force the
protected `W W` supply to spend one paid event, and it cannot by itself support
strict price descent.

## Decisive construction

Take `W` to be a closed normal term with `r >= 1` leading binders (the
concrete Lean check below uses `W = I`). Choose a closed non-normal `X` with no
normal reduct; the C021 family below has a rigid `Omega` prefix and supplies
such terms. Put

```
H_X = lambda u_1 ... u_r. X
Y_X = H_X H_X I ... I                 (r - 1 copies of I)
```

The first redex of `Y_X` has children `H_X` and `H_X`. They are closed, so a
closing substitution cannot alter them. `H_X` cannot reduce to `W`: its body
is the non-normal term `X`, whereas the body of `W` is normal. Thus the root
is admitted free under both the separate-child and joint-failure readings.

After the root contraction the residual has only `r - 1` fixed outer binders.
It still cannot reduce to `W`: such a reduction would give `X` a reduct to a
term consisting of the missing binders followed by the normal body of `W`,
which would be a normal reduct of `X`. The same argument applies to every
later residual (and the final residual is `X` itself). Thus the entire finite
supply path remains blocked by the same local test. In the concrete one-binder
case this is simply

```
(lambda u. X) (lambda u. X)  ->  X.
```

The initial redex is free although its result is exactly the original fixed
class. This is a direct second self-application using a blocked supply, with
no trailing protected field or history.

## C021 infinite-family consequence

Under the standard C021 installation used in the settlement notes, let `J` be
the C021 classifier with the rigid zero prefix and distinct normal tags
`i_n`. Install the links

```
<1, i_n>  --  <0, X_n>,       X_n = J(<1, i_n>).
```

Set `L(x) = L_0(<0, x>)` and `F(x) = Omega L(x)`. Then for every `n`,

```
F(X_n) =beta Omega L_0(<0, X_n>)
         =beta Omega L_0(<1, i_n>)
         =beta X_n.
```

The exact C021 kernel and distinct normal tags give pairwise distinct classes;
the rigid `Omega` prefix makes every `X_n` non-normal and prevents a normal
reduct. Thus this is an independent infinite family for the minimal
`F(x) = Omega L(x)` shape, with only the one old payload occurrence and no
trailing `P` field.

For each `X_n`, `Y_{X_n} =beta X_n`, so `Y_{X_n}` is another spelling of the
same fixed class. The path `Y_{X_n} ->* X_n` can be followed through the one
old occurrence in `F`, yielding `F(Y_{X_n}) ->* F(X_n)`. If `X_n ->* T <-* F(X_n)` is
the fixed-point join, then

```
Y_{X_n}  ->*  T  <-*  F(Y_{X_n})
```

has a free first event. This is precisely the free-left comparison that the
proposed descent is meant to print. If a classifier projection duplicates or
erases the occurrence, that is an additional residual-tracking failure, not a
repair of the rule.

## Erasure negative control

The local test also admits a redex whose entire blocked-looking branch is
erased, for example

```
(lambda q. X) (H_X H_X)  ->  X.
```

The free event has no residual in the result. A local child condition therefore
cannot yield a persistent token that forces a later visible payment; copying
the wrapper under an outer substitution only repeats the same problem.

## Lean evidence

The stdin source `wrapper.src` and transcript `wrapper.log` were run from the
pinned formal tree with:

```
LEAN_NUM_THREADS=1 lake env lean --stdin -DwarningAsError=true -j1 \
  < wrapper.src
```

The check passed. `first_root_is_free` was accepted with only `[propext,
Quot.sound]`, and `wrapper_reduces` was accepted with no axioms. The source and
log hashes are:

```
wrapper.src  dcba864943e6b106242ced3bc56b61f927a305a27922dd4b83d42e49f4582436
wrapper.log 1e8879ed1b5f8290c6fc97bfa685fcd7c5dc4a672c22875a0432f676a0a3438a
```

The Lean wrapper uses `A = lambda x. lambda y. y`, `W = I`, and
`Q = (A A) W`: the first root is admitted by the child test, while
`Q ->* W`. This is the finite concrete instance of the general construction.

## Scope and repair boundary

The C021 installation and pairwise-distinctness step are an ordinary
construction assumption from the settlement notes, not a new fully formalized
theorem in this scratch. The falsifier itself is independent of that
installation: it only uses beta conversion, a closed normal `W`, and a closed
non-normal/no-normal-reduct `X`.

To rescue the proposal one would need a genuinely beta-class-invariant global
charge—for example an ancestor/residual token that survives administrative
expansion, erasure, and duplication—or a different price notion that charges
these wrappers. That is a new rule and requires a separate computability and
free-delivery proof; it is not the stated most-liberal single-call exception.

---

# Correction to the single-call verdict

The earlier `FALSIFIED` writeup overreached. Its wrapper proves only that a
free first event can take `Y` to `X`:

```
Y ->free* X.
```

The policy under review requires a comparison ending at a common target
`T`, with the complete left arm `Y ->* T` free, while the other arm is the
allowed `F Y ->* T`. A free prefix `Y ->free* X` says nothing about whether
the continuation `X ->* T` is free. Nor does beta-congruence alone prove that
the right arm `F Y ->* F X` is delivered without a second paid event after
list projection or arbitrary residual work.

Therefore the old administrative wrapper is a valid negative control against
a *first-step* argument, but not a counterexample to the full grant policy.
Keep `verdict.md` as the historical first-step analysis; the correct status
for the end-to-end single-call claim is **UNRESOLVED by that wrapper**.

The new `zerotag` audit attacks a different, stronger point: for a genuinely
searchable and beta-saturated grant predicate on both tag coordinates, a
single guarded diagonal produces infinitely many missed tag classes. That
argument does not infer a free comparison or a price descent; it only rules
out the predicate's claimed coverage.

## Independent tests under binders

# Sideroute plan: protected `W W` coverage

## Question

Assume `F x = Omega (L x)` where `Omega` has no abstraction reduct, `L` is
the C021 list, and `P = W W` with `W` closed normal and `P -> G P ->* F P`.
The root step of `P` is the only non-idle first step.  Can every other fixed
beta-class be represented by a witness `y ->* T <-* F y` whose left path
uses only free contractions, even when residual copies of `P` occur under
binders or in side computations?

## First falsifier

Try a duplicating or erasing context around a marked `P`, then a rigid-`Omega`
context where a marked occurrence survives.  A literal-child gate is not
enough if beta expansion can hide `P` or a substitution can duplicate it.
Conversely, test whether the rigid head forces every surviving mark to be
irrelevant unless it is the root event needed to expose `L`.

## Route and stop rule

1. Reconstruct the exact C021 occurrence of the old payload and the `P` root
   reduction from the current sources.
2. Check residual marking through erasure, duplication, and binders with a
   small actual-syntax Lean stdin lemma where this resolves a named risk.
3. Attempt a residual projection proof for a free witness; record the exact
   point where it needs a C021-specific permanence lemma.
4. Stop at a proof, a genuine fixed-class counterexample, or five failed
   variants at the same residual obstacle.  A syntactic beta-expansion
   example alone is evidence against a literal gate, not a counterexample to
   class-level coverage.

No repository or public changes are part of this investigation.  All tests
and reports remain private.

---

# Sideroute verdict: residual `W W` coverage

## Question and setup

The J28 claim uses `F x = Omega (L x)` with the C021 list `L`, and a
protected representative `P = W W`, where `W` is closed and normal.  The
root contraction of `P` supplies the only intended protected first step; the
published construction has no trailing `P` after the transition to `F P`.
The question here is stronger: for every other closed fixed class, can one
choose a witness `y ->* T <-* F y` whose left path never uses the protected
`W W` contraction, even if a spelling contains residual copies under binders
or in side computations?

## Controls and exact check

`residual-controls.lean` was checked from the pinned formal tree with:

```text
export LEAN_NUM_THREADS=2
lake env lean -DwarningAsError=true -j1 --stdin < residual-controls.lean
```

The check passed.  It establishes the following controls (the file imports
only the existing `FrontierResearch.Factor` interface):

* If `R` is normal, every parallel step from `R R` is idle or its root
  contraction.  In particular, the first non-idle step of `P = W W` is the
  protected root step (`protected_first_round`).
* A marked occurrence can be erased:
  `(lambda z. I) P -> I`.
* A marked occurrence can be duplicated:
  `(W) P -> P P`, and the duplicated pair can occur beneath a binder.

The theorem diagnostics were `[propext]` for the first-round theorem,
`no axioms` for the direct erasure and duplication controls, and
`[propext, Quot.sound]` for the binder lift.  These are library/interface
dependencies, not `sorry` or an unproved project theorem.

Thus a literal “both children are syntactically `W`” gate is not stable under
beta residuals, and an affine residual argument is unavailable.  This is a
real obstruction to the naive free-left projection, not evidence that J28 is
false.

## Synchronization attempt

For a finite spelling, the natural repair is to replace each visible `P` by a
shielded copy `F P = Omega (L P)` before beginning the counted path.  If the
payload permanence property held, duplication would copy a rigid-`Omega`
shield rather than an exposed `P`, and the finite inactive copies could be
synchronized away.  This would also avoid relying on a trailing `P` in the
printed protected construction.

The missing lemma is open and C021-specific: every reduct of `Omega (L M)`
must keep the old payload from becoming an operator that can feed an
enclosing redex (or an equivalent precise residual statement).  C021's
literal old-payload slot is an argument of `a`, but a decoded program can
duplicate, discard, or return that argument.  The existing closed
`Links.extract` certificate does not establish this open residual claim for
an arbitrary closed spelling.  Rigid `Omega` blocks its own head, but does
not by itself prove permanence through all decoded list applications.

There is a second gap even if the shield lemma is supplied.  An arbitrary
fixed witness may contain a context that demands another protected increment
(schematically, a context applying the installed `F` to a protected payload).
Preprocessing one occurrence then changes the required path from `F P` to
`F (F P)` rather than eliminating it.  “No trailing `P`” proves a property of
the selected `P` construction; it does not rule out such a context in every
other fixed class.  I found no closed fixed-class counterexample realizing
this demand, but no coverage theorem excluding it either.

## Probe ledger

1. Literal-child protected gate — **FAIL** as a beta-invariant: erasure and
   duplication controls above.
2. Affine residual assumption — **FAIL**: the same marked occurrence can be
   copied under a binder.
3. Shield every source `P` by `F P` — **CONDITIONAL PASS**: plausible for a
   finite path under payload/operator permanence; the required open C021
   lemma is absent.
4. Synchronize all nested copies with one spelling — **CONDITIONAL**: works
   for finitely many inert shielded copies, but arbitrary contexts may demand
   another protected increment.
5. Use a standard Curry fixed-point spelling with a different root —
   **UNRESOLVED**: it supplies a candidate free first step, but neither
   inequivalence to `P` nor coverage of all fixed classes has been proved.

## Verdict

**UNKNOWN, not a counterexample and not a proof.**  Certified progress is the
forced first-round lemma and the explicit erasure/duplication/binder controls.
The J28 coverage premise remains unproved.  The decisive next question is to
formalize an open C021 payload/operator-permanence lemma and then prove (or
refute) that every fixed witness containing a protected residual has an
alternative spelling that does not require another protected increment.
