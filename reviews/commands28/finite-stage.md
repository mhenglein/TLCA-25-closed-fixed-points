# Literal loop and stage reviews

28 December 2026 · [Read the disposition first](finite.md) · [Lean inputs](../../notes/commands28/finite-replay.md). The following are dated working notes. Local filenames identify the original trials. Where a claim changed, see the disposition above.

# U18 countstage plan

Question: for the literal `Stages.item c k X` or a `Stages.stage c k X R`
with a fixed explicit tail `R`, can `p` ordinary (`some true`) parallel rounds,
interleaved with arbitrarily many tight free (`none`) rounds, create more than
a uniform number of permanent applications on the right tail before the path
enters an arbitrary closed payload?

Inputs: draft #196 pin `5e3ef53e73658b94db3402e7d4e75ddb9f864e3b`, base
`2d6fe3160a8816a06a16f183d0a870122a509a89`; exact declarations from
`lead/Fit.src` and `formal/FrontierResearch/Stages.lean`.

Plan:

1. Audit `Depth28.Safe`, `Gate`, `Pulse`, and the literal `D`, `Y`, `fixF`,
   `fixG`, `item`, and `stage` definitions. Treat `c` fields and payloads as
   opaque leaves.
2. Define a portable outer-tail rank on an abstract application skeleton and
   test the proposed replacement `Y : Tail` with paid rewrite
   `Y -> λh. h (Y h)`. Prove/try to refute that a `none` round leaves the rank
   unchanged and a `some true` round raises it by at most one per spine.
3. Check copies under binders and substitutions. In particular, literal
   `D D` is not a free redex because its operand is β-equivalent to `D` under
   the identity closing substitution; any newly generated `Y h` must retain
   a non-safe one-binder operator in the actual F/G body.
4. If the typed abstraction cannot justify the actual untyped declarations,
   record the exact missing premise or a counterexample rather than claiming
   the bound.

Stop at a proved ordinary lemma, a genuine counterexample, or five failures
of the same premise. No repository/public writes.

---

# U18 controls

## Literal `D D` tight-round control

Question tested: does `Pulse none` ever change the closed literal
`Stages.Y = Stages.D · Stages.D`?  Result: **PASS** for the exact `Depth28`
declarations at the pinned input.

Inputs:

- `lead/Fit.src`, SHA-256 `9feb9999717e68752da1abe453931bed4861dccba5dad2ec9eebf74c12f8cfa0`
- `formal/FrontierResearch/Stages.lean`, SHA-256 `2bc925e02296fdddd04463b7cc63f572302fb709b899baaf8a3c86a70812aba7`
- draft #196 pin `5e3ef53e73658b94db3402e7d4e75ddb9f864e3b`

Command (run from `formal/`):

```text
{ sed -n '1,5550p' lead/Fit.src; cat <<'EOF'
namespace FrontierResearch.Depth28
open T Stages Factor Bohm
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable [e : Trap28.Target]

omit e in theorem nD_countstage : normal (Stages.D : Closed) = true := by
  simp [Stages.D, normal, absHead]

omit e in theorem notSafeD_countstage : ¬ Safe (Stages.D : Closed) := by
  intro h
  have q := h.2 (fun x => nomatch x)
  apply q
  change Beta (Stages.D : Closed) Stages.D
  exact .refl

theorem noTightY_countstage {z : Closed}
    (h : Pulse none (Stages.Y : Closed) z) : z = Stages.Y := by
  have nD : normal (Stages.D : Closed) = true := nD_countstage
  cases h with
  | root g l r =>
    rcases g with h | h | h
    · cases h
    · cases h.1
    · exact (notSafeD_countstage h.2).elim
  | @app _ m n p q l r =>
    have lp : p = Stages.D := by
      exact normalRigid nD l.forget
    have rq : q = Stages.D := by
      exact normalRigid nD r.forget
    cases lp; cases rq; rfl
end FrontierResearch.Depth28
EOF
} | LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1 --stdin
```

The full source plus the appended theorems compiled with exit code 0.  The
diagnostic log is `countstage-check7.log`, SHA-256
`988f54c1e8e1b1fef904cc613a05735cbbc5ad4c649ce780ca7c546c922848a1`.

The proof uses the exact fact that `D` is normal and that `Safe D` is false;
it does not establish anything about an arbitrary typed replacement for `Y`.

The second theorem is the context form:

```text
noTightY_app_countstage
  : Pulse none (Y · v) z → ∃ q, z = Y · q ∧ Pulse none v q
```

Thus a tight round can reduce the argument of a literal `Y`, but it cannot
open the `D D` at its head.  This is the exact part of the proposed typed
replacement that is currently formalized.

The same statement was then lifted over `Rounds w` with `w = []`.  Since
`mark none i = i`, an arbitrary number of `none` steps is represented by the
empty word; the `some` branch is ruled out by the index equation.  The
successful control is `noTightY_any_gen_countstage` in stdin run 12 (exit
code 0, same source hashes).  It proves:

```text
Rounds w s z → w = [] → (∃ v, s = Y · v) → ∃ q, z = Y · q
```

This closes the “any amount of tight free work opens `Y`” objection for the
literal fixed point.  It does not by itself control safe redexes elsewhere in
the stage exterior.

---

# U18 countstage review

## Verdict

The literal generator invariant is **PASS**.  At the pinned `Depth28`
declarations, an arbitrary number of tight (`none`) rounds cannot open the
literal `Y = D D`, and cannot remove a leading `Y` from an application whose
operator has that shape.  The same control specializes to the actual
`Stages.gAt c k` and `Stages.fAt c k` exteriors.

The proposed **full bounded-growth lemma is not established by types alone**.
The abstract `Barrier.Loops.growth` theorem is sound and compiled, but the
current positive draft does not yet connect the actual C021 `item`/`stage`
exterior to an instance of `Loops D` plus its head-splitting hypothesis.  Thus
the result is a verified bridge, not yet a complete C021 bounded-round proof.

## Exact evidence

Inputs:

- `lead/Fit.src`, cutoff line 5550, SHA-256
  `9feb9999717e68752da1abe453931bed4861dccba5dad2ec9eebf74c12f8cfa0`.
- `formal/FrontierResearch/Stages.lean`, SHA-256
  `2bc925e02296fdddd04463b7cc63f572302fb709b899baaf8a3c86a70812aba7`.
- Draft #196 pin `5e3ef53e73658b94db3402e7d4e75ddb9f864e3b`.

Successful appended sources are preserved in:

- `fit5550_head-success.src` (SHA-256
  `6b4e88144daa8931f489fbc7c677119b74ec6583205c72614d55c2d178629d72`).
- `fit5550_rounds-success.src` (SHA-256
  `7b663575bfb57675ae1f535383c3f6a9b1b419a26bf9b60fe685ecf57a5c14e1`).
- `fit5550_specialized-success.src` (SHA-256
  `446fbc95ae2fb24fa8b318f631403f80069b4fb60ad5077182c5da9f97eee582`).

Each source was appended to the stated cutoff and checked with:

```text
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1 --stdin
```

The complete saved append (head plus specializations) exited 0 in
`countstage-saved-all3.log`; the rounds append exited 0 in
`countstage-saved-rounds.log`.

## Proved literal controls

The appended theorems prove, for arbitrary variable type `A`:

1. `normal D = true`.
2. `¬ Safe D`, by the identity/empty substitution producing
   `Beta D D` by reflexivity.
3. `Pulse none Y z -> z = Y`.
4. `Pulse none (Y · u) z -> ∃ q, z = Y · q ∧ Pulse none u q`.
5. `Rounds w s z`, `w = []`, and
   `s = (Y · u) · v` imply
   `∃ u' v', z = (Y · u') · v'`.

The last result is the needed context form: a tight round may reduce the
right argument, but cannot contract `D D` at the leading operator.  Induction
over `Rounds` handles any number of tight rounds; `mark none i = i`, while a
paid `some` branch contradicts the empty-word hypothesis.  `Pulse.lam` and
the arbitrary `T A` parameter mean the local argument also survives copies
under binders when it is applied at that head.

The specialized checks prove the same leading shape for `gAt c k` and
`fAt c k`, after unfolding their actual definitions.  Their source is exactly
`(Y · lambda-body) · w(index c k)`; the theorem does not treat the displayed
`G`/`F` names as opaque aliases.

## Review of `Positive.src`

`lead/Positive.src` itself compiled with warning-as-error and exit code 0
(SHA-256 `0996e82bb6257803e36e2189d7aa3f350cfe4ef57e47d7b48186a2cf7fb05423`).
Its `FrontierResearch.Depth28.Barrier.Loops.growth` proof is structurally
sound:

- `Loops.full` uses `Stages.cut` to show every finite head development of a
  looped head ends in an application.
- `Loops.inert` therefore makes the looped head inert (it cannot reduce to a
  lambda).
- `Loops.kept`/`persistent` preserve `Tall i` along every reduction.
- `Loops.push` manufactures an arbitrary requested right-tail depth.
- `Loops.growth` combines `push` and `persistent` to obtain `Growth R`.

This is stronger than “one selected path grows by `C` per paid round”, but it
has a different quantifier shape: for each desired `i`, it first chooses a
finite head path to a state whose *all* reducts are `Long i`.  It is not a
direct `baseline + C*p` upper bound on a state after exactly `p` ordinary
rounds.

## Remaining gap / precise handoff

The generic typed proposal (`Y : Tail`, `F : Idx -> Payload -> Tail -> Tail
-> Tail`, `G : Idx -> Tail`, and a paid rewrite for `Y`) is insufficient by
itself.  It lacks the following semantic obligations:

- **Free opacity:** no tight step contracts a generator `Y`, including under
  binders or after a closing substitution.
- **Single-spine projection:** each paid wave exposes at most a fixed number
  of new permanent applications on the selected right spine.  `Pulse` is
  parallel, so “one redex per round” is not automatic.
- **Payload boundary:** opaque `c` fields and arbitrary `X` cannot be moved
  into operator position before the boundary is reached.
- **Baseline:** a fixed explicit tail may already contain arbitrarily many
  `item` nodes.  Any direct rank bound must be
  `baseline(c,k,R) + C*p` (or an explicit finite recurrence), not merely
  `C*p`.

The current `Positive.src` `Exterior`/`Pattern` route supplies the cutoff and
finite-pattern machinery, while `Loops.growth` supplies an abstract growth
route.  A complete application still needs an explicit lemma instantiating
`D` and `Loops D` for the actual C021 stage exterior, or a separate rank
theorem proving the three obligations above.  Do not call U18 solved until
that connection is written and checked.

---

# Ordinary exterior audit (U18)

Date: 2026-12-28

## Question and verdict

Question: does `lead/uex18.md` give a complete ordinary proof of the C021
exterior condition used by `Depth28.Call.unbounded`, when read against the
actual declarations in `lead/Positive.src` and the qualification in
`lead/uresult18.md`?

Verdict: **not yet complete, but no concrete lambda-calculus counterexample was
found to the proposed rank/slice construction.** The recurrence and the
bounded shape checks are plausible and the weak-head transport argument is
compatible with the checked interfaces. However, the ordinary proof still
asserts several semantic bridges that are not proved. The decisive missing
bridge is the instantiation of the abstract `Loops.growth` theorem for the
actual untyped C021 stage family, together with the bracket/rank residual
lemma needed to establish its hypotheses. Therefore this is a conditional
blueprint, not an established `Exterior` proof.

## Inputs and checks

Inputs read:

* `lead/uex18.md`, 103 lines, SHA-256 not rewritten here (the relevant claims
  are cited by line below).
* `lead/uresult18.md`, especially §6, lines 87--91.
* `lead/Positive.src`, SHA-256
  `0996e82bb6257803e36e2189d7aa3f350cfe4ef57e47d7b48186a2cf7fb05423`.
* `formal/FrontierResearch/Stages.lean`, SHA-256
  `2bc925e02296fdddd04463b7cc63f572302fb709b899ba8a3c86a70812aba7`.

Command run on the pinned source:

```text
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1 \
  lead/Positive.src
```

Result: exit 0. This verifies the abstract `Barrier.Loops.growth`,
`Pattern.finite`, `Ceiling`, `Complete`, and `Exterior` interfaces and the
weak-head/rectangle controls. It does **not** instantiate an actual C021
stage exterior; `Positive.src` contains no theorem turning the raw stage
grammar in `uex18` into a `Loops` object.

Existing bounded controls were also checked before this audit:

```text
python3 .../experiments/commands28/ranks.py
python3 .../experiments/commands28/rerank2.py
```

They report `PASS 96 schedules` and `PASS 99 additional rank checks` (ranks
through 3, with bounded tail widths). These are model checks, not a proof for
arbitrary payloads, ranks, or simultaneous reductions.

## What survives the audit

1. The proposed grammar is internally coherent on the tested canonical
   skeleton. The `F` recurrence passes the supplied payload once and retains
   the tail once (`uex18.md:68--75`), so the claimed single live `P₁` position
   and finite tree are not contradicted by the bounded tests.

2. The terminal distinction is sensible: a raw terminal `Y J i` must not be
   counted as a permanent tail cell, and the extra `+1` in `N=w+2r+1` is the
   right kind of margin (`uex18.md:89`). No small canonical counterexample to
   that convention was found.

3. The direction of the weak-head lifting argument is supported by the checked
   `Barrier.transport` interface: a `Path` after a budgeted round can be lifted
   to a `Path` before it while preserving the round budget. This supports the
   shape of `uex18.md:91--93`, but not the missing exterior premises.

4. The abstract theorem itself is sound on its stated hypotheses. In
   `Positive.src`, `Loops.growth` derives `Growth R` from `Loops D` plus the
   head-splitting hypothesis; the audit found no defect in that abstract
   implication.

## Defects that block approval

### 1. “Ground types” are not an untyped invariant

`uex18.md:21--26` introduces ground types `I`, `P`, and `T`, while the target
calculus is untyped. Lines 38--40 then use those types to conclude that no
bracket can become a function supplied by the exterior. The prose does say
that arbitrary data are retained at the bracket positions, so this is not an
immediate counterexample; nevertheless a type assignment to an erased model
does not prove the corresponding raw statement. An arbitrary closed index or
payload can itself be an abstraction or contain redexes.

Repair: define a raw decorated grammar (with explicit de Bruijn scope) whose
holes are `I`, `P₀`, and `P₁`; prove closure under renaming, capture-avoiding
substitution, every `Pulse` constructor, and positive `Y` opening. Prove the
one-use/location invariant that `P₁` occurs only as the `u` argument of `f`,
never in operator position. The existing strict `Seal.subst` lemmas only prove
stability of the gate; they do not prove this bracket projection.

### 2. The rank residual lower bound is asserted

At `uex18.md:46--50`, the claim “after `r` paid rounds every remaining `Y` has
rank at least `p-r`” must cover root contractions, contractions under binders,
duplication and erasure by substitution, and parallel selections in both a
body and its argument. “A newly created residual cannot also be selected” is
plausible for one `Y` expansion but is not a residual theorem for the whole
parallel relation. Tight/free steps being rank-neutral also needs the same
induction.

Repair: annotate raw terms with ranks and define a residual/minimum-rank
measure. Prove the claim by the four `Pulse` cases, including the substitution
case, with a lemma that an occurrence created by a selected redex is fresh for
that round. Keep a separate lemma for rank-zero `D D` opacity; do not infer it
from an erased constant.

### 3. Common completion is under-justified

`uex18.md:52--54` says all positive ranks can be expanded to zero, then
structural beta-normalized, and that every residual has the same structural
normal form. This needs a commuting/residual argument: expansion can occur
before or after a structural contraction, and a contraction can duplicate a
ranked term under a binder. Confluence of the simply typed *erasure* is not by
itself a proof that each raw residual reduces to the same annotated completion.

Repair: use a finite annotated rewrite system, prove termination of positive
rank expansion, and prove a commuting square with structural beta (or define a
deterministic normalizer and show every residual reaches it). State exactly
which rank-zero constants are opaque during this normalization.

### 4. Slice lifting / payload preservation is not stated as a lemma

`uex18.md:42` and `:54` claim that every surviving `P₁` copy projects to a
tight path with the same flag/budget, including after exterior substitution,
duplication and idle rounds. But `Complete` quantifies over *every* endpoint
and requires a single relation `R(t,w)`; the text does not define the projected
source/target relation or prove it for all root and under-binder cases.

Repair: state `sliceLift`: for every decorated parallel step, each surviving
`P₁` residual has a projected `Rounds` derivation with the same admissible word
and budget. Prove it by the four parallel constructors plus substitution and
renaming. Then close unused names and apply the existing `Seal.subst` stability
lemma. “Insert idle rounds” is valid only after the word-preservation lemma is
explicit.

### 5. The recurrence and scripts do not cover arbitrary residuals

`uex18.md:68--75` gives a convincing canonical recurrence, and the two scripts
pass bounded cases. They do not cover arbitrary current data terms, arbitrary
`P₁` reductions, rank residuals, or all simultaneous choices. In particular,
the assertion that every residual normalizes to the same fixed skeleton and
that `P₁` has one live position needs a structural induction over a decorated
grammar, not only a check for `p≤3`.

Repair: define the finite tree grammar and prove a normalizer theorem for every
decorated residual. Prove linearity of the `u` argument and explicitly handle
the body/argument duplication case. Retain the scripts as regression evidence,
not as the universal proof.

### 6. The actual `Loops`/`Growth` instantiation is missing (decisive)

At `uex18.md:83--87`, the text says the inert-head argument is “precisely
`Loops.full` and `Loops.inert`” and then invokes persistence/growth. But it never
defines the predicate `D` for the actual raw heads nor proves, for every allowed
filling of `I`, `P₀`, and `P₁`, the two hypotheses of `Loops`: a path to a lambda
and the substitution decomposition with `D g` and `D m`. The formal theorem
`Loops.growth` cannot apply until those facts are supplied.

Repair: define `D` as the set of all raw heads of the finished decorated stage
grammar, including arbitrary permitted data/payload fillings and rank-zero raw
`D D` residuals. Prove the head-opening path, prove the exact substitution
equation, and prove the resulting children stay in `D`. Only then invoke
`Loops.growth` to obtain `Growth R`.

This is exactly the obligation left open in `uresult18.md:87--91`, which says
the checked Lean code does not construct the worker from a machine model or
formally implement abstraction of arbitrary stage reductions by ranked
exteriors.

### 7. The ceiling formula needs a universal tail-depth invariant

`uex18.md:89` gives `w+2r` and tests nested canonical positions. For arbitrary
residuals it must prove that every positive `F`/`G` rank contributes exactly
the claimed direct right-edge cells, that copies under binders do not create an
unaccounted tail, and that the terminal exception is preserved after raw
reductions. The bounded `rerank2.py` output cannot establish this for all `r`
and all fillings.

Repair: define `tailDepth` on the decorated grammar and prove the recurrence
for each expansion and structural substitution. Prove a completion with depth
at most `w+2r`, then choose a strict `N` larger than the bound and separately
prove the terminal raw `Y J i` is not a permanent cell.

### 8. `Pattern`/`Complete`/`Exterior` are announced, not assembled

`uex18.md:95--103` says to “formally assemble” `Pattern.payload`,
`Pattern.empty`, `Pattern.cell`, and `Pattern.front`, but gives no explicit
finite tree, node labels, or `Complete` proof. This is the theorem needed by
`Exterior`; it is not merely a presentation step. The recursive child branches
can have their own fixed skeletons and their own arbitrary source terms.

Repair: for each fixed `p`, define an explicit finite tree indexed by the
normalized stage locations. Give each node its own `R_q`, prove its `Pattern`
property and `Complete` property, and then invoke `Pattern.finite`. Do not reuse
the parent skeleton silently at a child.

### 9. Quantifier / fixed-skeleton wording needs tightening

`uex18.md:79` defines `R(t,m)` using “one fixed finished stage pattern” and
then allows permitted bracket scopes. It must be clear whether the pattern is
fixed before `t`, before the endpoint, or per recursive child. The `Complete`
quantifier is over all endpoints and all `z`; a family of patterns chosen after
seeing the reduction would not suffice.

Repair: index the finite family by a precomputed tree location `q`; define
`R_q(t,m)` before any reduction and prove `Complete_q`. The final `R` is the
finite union with explicit parent links.

## Stress-test outcome

I looked for a direct failure in the claimed `F`/`G` recurrences, the “single
live `P₁`” assertion, the terminal-cell exception, and the weak-head lifting
direction. No concrete raw lambda counterexample was found. The rank scripts
pass their stated bounded domains. This is positive evidence for the design,
not evidence that the universal exterior theorem is proved: the failures above
are missing lemmas and an absent instantiation, not refutations.

## Handoff

The current result should be recorded as **PENDING / conditional ordinary
proof**, not `established`. The next smallest decisive test is to write the
actual decorated raw grammar and prove the `Loops` predicate plus `sliceLift`
for one arbitrary rank `p`; if either fails, the exterior route is refuted at
the precise failing constructor. If both pass, repeat the proof for the finite
`Pattern` assembly and ceiling recurrence. Until then, `Depth28.Call.unbounded`
has checked abstract prerequisites but not the claimed C021 exterior worker.
