# Hostile tests for moving tags

[Current review](absence.md) · [Proof](../../notes/commands28/absence.md) · [Replay](../../notes/commands28/absence-replay.md)

The first report tests the older Discount28 metric. It is an appropriate objection to using literal equality with a possibly changing choice. It does not test the current Trap28 metric. Its suggested requirements are not all necessary. In particular Trap28.Call.halves and detects permit arbitrary closed tags without normality, and Call.rigid checks the Ω presentation. The control file is PairProbe. The final review concerns the actual new suffix.

## Working records

# Zero-gate audit plan

## Question

Audit the payment/descent argument for the tagged self-application

```text
W(t) = lambda x. x S t D A B (x x)
P(t) = W(t) W(t)
```

where the decoder reaches `F = Omega (L -)` without consuming the recursive
right copy.  A selected tag `j` may be granted a free root, while the missed
tag `i` and all of its residuals should remain paid.  Check this for arbitrary
closed tag descendants, substitution under binders, decoder arms and early
common endpoints.  Keep the distinction between the rigid-zero operator
`F = Omega (L -)` and the literal C021 classifier `C = lambda x. L(x)`.

## First falsifiers

1. A non-normal selected tag: does a selected `W(j)` lose its gate after an
   internal tag step?  If yes, exact-tag normality is essential.
2. Descendant closure: can a descendant of selected `W(j)` equal a forced
   `W(i)` or one of its delayed wrappers for `i != j`?  A positive instance
   would defeat payment; otherwise record the required beta-inequivalence.
3. An administrative expansion with a selected operand: does a free erasing
   redex around an arbitrary fixed representative really give a zero-cost
   comparison, or does the one-way path to `F` still require the protected
   root?
4. After the protected root, can the decoder reach `F` without another
   payment?  Check the literal `G(t)` path and the recursive right copy.
5. Does the early-endpoint/pending argument transfer from `C = lambda x.L(x)`
   to `F = Omega (L -)`?  If the head part transfers by rigidity, is the
   C021 projection still available under the rigid zero?

## Stop rule

Stop at a proof, a genuine fixed-class/payment counterexample, or five
failures at one obstacle.  All evidence remains private and portable; no
repository or public changes are part of this audit.

---

# Zero-gate audit report

## Verdict

**Conditional pass for the checked canonical spine; no unconditional proof for
arbitrary tag descendants or for the rigid-zero presentation.**  I found no
genuine counterexample to the revised `Discount28` payment argument when the
selected seed is closed normal, the gate is closed under residuals, and the
right target is the literal C021 classifier.  I did find two real limits:

1. an exact gate is not stable for an arbitrary (possibly nonnormal) tag; and
2. the checked descent is against `C = lambda x. L(x)`, not automatically
   against the separate operator `F = Omega (L -)`.

The private Lean controls are in `gate-controls.lean` and its transcript in
`gate-controls.out`.

## Exact residual control

The tag-bearing part of `Clock.drive` has the shape

```text
lambda x. x S t D A B (x x).
```

The checked control uses the same variable/tag placement.  With
`u = I I` and `v = I`, it proves

```text
W(u) -> W(v)
```

by reducing only the tag slot.  Therefore an exact gate selecting `W(u)` is
not preserved by residuals: it accepts the source but rejects the reduct.
This is the reason normality is not cosmetic.  For the actual indexed tags,
`driveNormal` supplies that normality, and the existing `Gate.keep` proof is
valid.

The same file defines the descendant closure `DescGate(p,n) := p ->* n` and
checks its transitive stability under one further parallel step.  Thus an
enlarged gate may safely grant all descendants, but it must be defined with
renaming/substitution closure as well as reduction closure when it is used
under binders.

For distinct **normal** indexed tags, the enlarged gate cannot accidentally
grant a forced `W(i)`: a reduction from normal `W(j)` is the term itself, and
the literal tag-injectivity proof gives `W(j) != W(i)`.  The same shape check
is needed for every delayed wrapper `add n (W(i))`; this is exactly what the
checked `addTag`/`chargeSeed` argument supplies.  It would fail if tags were
allowed to be beta-related or if the gate included an unproved c.e. superset.

## Hostile alternative spellings

There is an important distinction between a free first redex and a free
comparison.  If `p = W(j)` is the selected operand and `R` is any closed term,
the administrative expansion

```text
E_R = (lambda z. R) p
```

has a free erasing root and reduces to `R`; `administrativeFree` checks this
in the minimal free-root calculus.  This does **not** by itself give a
zero-cost receipt for a fixed class.  The right arm must also reduce from
`F E_R` to the same endpoint.  In the constructions under review fixedness
is supplied in the forward direction

```text
R ->* F R,
```

so the right arm generally reaches `F R`, while the free left arm stops at
`R`.  The protected root in `R` is still needed to join those endpoints when
`R` is a missed tag.  If a future construction instead supplies
`F R ->* R`, or supplies a free path from `R` to a common reduct of `R` and
`F R`, then this expansion gives a zero-cost comparison for **every** fixed
class.  Any proposed one-exception metric must explicitly rule out that
directed-reversal case; merely checking the first redex is insufficient.

This is also why the “no second payment” claim must be stated carefully.  In
the checked `Clock` path, after the paid `W(i) W(i)` opening, the exposed
decoder `G(i)` reaches the supplied fuel `F` using boxes, `pi`, and the
selector, while leaving the recursive right copy as an argument.  No second
`W(i) W(i)` contraction is needed for this decoder step.  That statement is
about the literal decoder path, not about arbitrary alternative spellings.

## `F = Omega (L -)` versus `C = lambda x. L(x)`

The current checked descent (`pending`, `MeterProject.project`, and
`Scope.excludes`) uses the literal C021 classifier `C = lambda x. L(x)`.
`pending` excludes an early endpoint by analyzing the C021 body and its
pending binders; `project` then descends through the indexed list to an old
payload or raw endpoint.

The `Clock` decoder itself accepts arbitrary closed fuel, so it can reach
`F = Omega (L -)` after the paid opening.  But the lower-bound proof does not
automatically follow.  For the rigid-zero form, every reduct of
`Omega (L Y)` retains the rigid `Omega` head.  A separate head lemma should
make the early-endpoint exclusion easier, but the C021 projection still needs
to be lifted through that rigid wrapper (or the right target must be changed
back to the literal classifier).  No such lifted projection is present in
the checked suffix.  Consequently a hostile `D_0(Y,F Y)` test against
`Omega (L -)` is outside the theorem proved for `C` until that factorization
is supplied.

## Five probes

1. Exact gate with arbitrary tag — **FAIL**: the Lean residual control shows
   loss of eligibility after a tag contraction.
2. Descendant-closed gate — **PASS conditionally**: reduction closure is
   stable; substitution/renaming closure and no-cross-tag injectivity remain
   explicit hypotheses.
3. Selected-operand administrative expansion — **NOT a counterexample by
   itself**: it gives a free left step, but not necessarily a common endpoint
   with `F E_R` under the forward fixedness direction.
4. Decoder after the paid opening — **PASS for the literal checked path**:
   boxes/selector decode arbitrary fuel without consuming the recursive
   copy; this does not cover arbitrary spellings.
5. Early endpoint and projection for `Omega (L -)` — **OPEN**: the rigid-head
   part is plausible, but the C021 projection theorem is only stated for
   `lambda x.L(x)`.

## Required weakest assumptions

To retain the payment conclusion for every `i != j`, the rule needs at least:

* a residual-stable descendant predicate (reduction, renaming and
  substitution);
* normal, beta-inequivalent indexed tags with wrapper injectivity;
* an explicit no-cross condition excluding every forced `add n (W(i))` from
  the selected descendant closure;
* a directed fixedness condition preventing the administrative expansion from
  joining at zero cost; and
* a projection/early-endpoint theorem for the actual target operator, either
  the literal `C` or a separately proved rigid-`Omega` lift.

Without these assumptions, the proposed effective gate does not exclude
every other class with one free receipt.  A083 supplies many inequivalent
missed tags, but it does not by itself provide the missing residual and
operator-specific projection lemmas.

---

# Trap28 zero-gate audit

## Question and test

Does the actual `Trap28` gate survive arbitrary beta descendants and
alternative spellings, while making a root whose two sides belong to the
protected `W(F,t)` class paid?  In particular, can a distinct tag be granted a
free receipt without an uncharged residual, binder substitution, decoder arm,
or early endpoint becoming a loophole?  I also checked the hostile shape
`D0(Y,F Y)` through the class-level comparison lemmas.

The checked input is `MissingTag.src`, SHA-256
`d32f5da854cb48db3942537437f542b81813e69e21de3efd21f614b06af99f9b`.
The portable check was:

```text
cd formal
export LEAN_NUM_THREADS=2
lake env lean -DwarningAsError=true -j1 --stdin < MissingTag.src
```

It exited 0 with no error or sorry diagnostic.  The printed Trap28 results
depend only on the expected quotient/propositional-extensionality axioms,
with `Classical.choice` additionally used by the collision/search corollaries.

## Verdict

**PASS for the semantic Trap28 payment and residual argument; no tag-normality
assumption is needed.**  The earlier `report.md` remains the control for the
old `Discount28`/`Meter28` gate.  Its adverse conclusions about an exact
syntactic gate and an unlifted rigid-Ω target do not apply to this source:
Trap28 changes the gate and proves the rigid lift directly.

The important qualification is that this is a semantic gate, not an
effective/c.e. implementation.  `Gate` contains the negative condition
`not (exists sigma, Paired m n)`, where `Paired` uses beta convertibility to
the target half.  The source proves the strongest residual facts for that
semantic rule, but does not show that the same rule can be realized by a
c.e. meter.  That effectivity bridge is still open.

## Why arbitrary descendants are covered

The actual definition is:

```text
Gate b m n := b = true or not Paired m n
Paired m n := exists sigma, Beta (sub sigma m) half and
                              Beta (sub sigma n) half
```

Here `half` is the protected closed term `W(F,t)`.  This is materially
stronger than the old exact two-binder test.

* `Gate.rename`, `Gate.subst`, and `Gate.keep` preserve the negative branch
  under renaming, substitution, and parallel residuals.  `Pulse.subst`,
  `Pulse.diamond`, and `strip` transport that fact through binders and
  crossings of a root.
* `half` says a one-round residual of `W(F,t)` is another `W(F,t')` with a
  parallel residual of the tag.  `halves` lifts this to arbitrary reduction.
  All fixed slots of `W` are checked normal; the tag slot is the only one
  allowed to move.
* `inject` and `detects` prove that beta equivalence of two `W` terms implies
  beta equivalence of their tags.  No normality of either tag is used.
* Consequently, if `u` is beta-inequivalent to the protected tag `t`,
  `unblocked` proves the root `W(F,u) W(F,u)` is free, and `freeOther` carries
  that free pulse through the literal decoder to
  `F (X(F,u))`.  This is the intended receipt for a missed class, not a
  protected-class payment loophole.

Conversely, `toll` proves that if both root children are beta-equivalent to
`W(F,t)`, then its gate bit is `true`.  Thus a rule selecting `t` makes the
protected root paid, while a tag `u` in a different beta class is free.  If
`i` and `j` are distinct beta classes, selecting `j` gives the expected free
`W(F,i)` receipt and paid `W(F,j)` receipt; selecting `i` reverses the roles.
There is no accidental cross-tag admission under this semantic gate.

## Payment descent for every spelling

The key theorem is `peel`.  It accepts an arbitrary mixed comparison from
`W(F,m) W(F,n)` to `z`, an arbitrary reduction from `F y` to that same `z`,
and hypotheses `Beta m t` and `Beta n t`.  It returns a strictly smaller
round count and a new tag `w` still beta-equivalent to `t`, together with a
comparison from `F X(F,w)` to `F y`.

The app branch follows `half` on both children.  In the root branch, `toll`
forces the root to be charged; `half` extracts the post-root tags, `supply`
exposes the decoder, and `readG` reduces the decoder to `F` without requiring
another `W W` payment.  The strict inequality is discharged in the source,
so this is a genuine well-founded descent rather than a first-redex claim.

`Frame.plain` supplies the early-endpoint exclusion and projection for the
literal C021 classifier.  `Frame.rigid` supplies the corresponding facts for
`coat (classifier c)`, using `omegaEnd`, `omegaLeft`, and `omegaRight` to
strip the rigid Omega head before invoking the plain projection.  This
directly addresses the old report's `C = lambda x. L(x)` versus
`F = Omega (L -)` concern for the actual `coat` presentation.

## Hostile `D0(Y,F Y)` and class-level alternatives

`easy F t y` is exactly a zero-round `Compare` from `y` to `F y`, so it
captures the hostile `D0(Y,F Y)` shape without assuming a canonical spelling.
`delivery` transports a zero-round receipt backwards through any free
residual.  `cheaper` combines the arbitrary right-side receipt, `peel`, and
`Frame.project`; it either projects to the same right endpoint or to the
chosen base set `B`, where `Local` supplies the receipt.  Strong induction on
the round count gives `avoid`, and hence `hard`:

```text
Local F B t -> Beta (X F t) y -> not easy F t y.
```

Therefore an arbitrary beta-equivalent spelling, including a hostile
`D0(Y,F Y)` candidate, cannot be a zero-cost receipt when `Local` holds.  The
source also makes the limitation explicit: `Local` is a substantial
class-level premise, not an automatic property of the construction.

`both` proves the dichotomy for the two supported presentations of `F`:
either there is an outside term, or every tag has an `End c` term beta-
equivalent to `X(F,t)` with no easy receipt.  `twoHeads` then derives
infinitely many fixed points and an outside term from `Local`.  Thus the
argument is an obstruction/theorem conditional on the supplied frame and
local premise, not yet a full TLCA25 solution.

## Remaining gap and handoff

The Trap28 source closes the previously suspected residual, binder,
non-normal-tag, decoder, and rigid-head gaps for its semantic `Gate`.  It does
not close effectivity: the negative beta-existence test in `Gate` is not shown
to be c.e., and enlarging an actual c.e. rule by an unproved syntactic
superset could reintroduce a cross-tag root.  It also does not prove `Local`
for an arbitrary classifier or identify a single effective metric realizing
the semantic gate.  Those are the next questions; the old `report.md` should
be read only as the previous-metric control, not as a refutation of Trap28.
