# First challenge and changed verdict

[Current review](discount.md) · [Proof](../../notes/commands28/discount.md) · [Replay](../../notes/commands28/discount-replay.md)

These are the reviewer's original working records in chronological order. The initial negative verdict applied the previous Meter28.Gate. Its objection to that rule stands, but it does not apply to the proposed Discount28.Gate. The second review examines the actual suffix. The unrelated weak-head mass formula below is for syntax counting occurrences. The price here is parallel depth. Simultaneous copies use the same flag, and the final supply has a normal argument. The exact price in the last review is a+1, the additional theorems are in Discount28.ExactAttack and the literal right operand is classifier c applied to an arbitrary input. The references to construction as a remaining bridge concern a formal implementation of the numerical worker for this example. Even a checked worker would only give counts one and infinity.

The three private suffixes qgate, replacement_gate and verdict2 give QOutside, Universal and SecondLook respectively with their indicated prefixes. To recover the inputs use the [runner](../../experiments/commands28/discountchecks.py). TRIALS denotes a directory for the extracted inputs.

## Working records

# Exact-price attack: ordinary versus mixed rounds

## Question

For the delayed fixed representatives `startFrom h F` / `point h F`, does
the mixed exact-price argument transfer to ordinary parallel rounds with a
uniform additive constant, or can ordinary minimum price differ by an
unbounded amount because the `tr (encode F)` delivery is only free in the
mixed metric?

## Assumptions and target

Use the definitions in `lead/Bill1.src`: `Pulse false` permits only a root
contraction whose operand has two leading binders; `Pulse true` is ordinary
parallel reduction; `Rounds` charges only true rounds. `Compare k x y` allows
an arbitrary right-hand reduction. The relevant fixed representative is
`startFrom h F`, and `Exact.exactBill` proves a mixed path of price `h` to
`F startFrom h F`.

I will test the strongest positive route: precompute the decoder/encoding
under a surrounding lambda or an enclosing normal context, then prove a
uniform ordinary bound `h+c(F)` (or an additive constant between ordinary and
mixed minima) for the delayed class. I will separately test the hostile
counterexample: choose `F` whose normal code has unbounded ordinary decoding
cost under any spelling, and check whether arbitrary right movement or a
different beta spelling can remove that cost.

## First falsifiers

1. `h = 0` and `h = 1`: verify whether ordinary delivery is already charged
   before the delayed prefix, invalidating a constant independent of `h`.
2. `F = I`, `F = const I`, and a code with a long finite normal body: compare
   `startFrom h F` with the obvious beta-equivalent spelling obtained after
   decoding. If the overhead depends on syntax size but not h, that supports
   an additive constant; if it grows with h or with the chosen spelling, it
   refutes the bridge.
3. Check whether a mixed zero round can simulate multiple ordinary root
   contractions in parallel. If so, no ordinary/mixed additive bridge can be
   inferred merely from `Pulse.forget`.
4. Try to formalize the only needed positive lemma: any mixed zero delivery
   used in `exactBill` can be moved under the enclosing `call h` without
   changing the paid count, then bound its ordinary cost by a constant for
   fixed `F`.
5. Check the minimum over *all spellings*: a spelling that has already
   decoded may make the ordinary price smaller, while a spelling containing
   an arbitrarily large suspended copy may make it larger. The relevant
   property is a lower/upper statement for the minimum, not for the
   canonical representative.

## Stop condition

Stop on a proof of a uniform additive constant, a concrete family refuting
it, or five failed variants of the same precomputation premise. Preserve all
Lean stdin inputs and outputs here; do not modify the repository.

---

# Hostile test of the replacement ordinary-price candidate

## Question

Does the proposed one-binder `W_i`/`N_i` replacement really make one tagged
row save a mixed zero round while every other row still has ordinary minimum
price `h`?  The test is against the actual `Gate false` and `Meter.root`
definitions in `Bill1.src`, not against a prose approximation.

## First falsifiers

1. If all `N_i` have the same two-leading-binder wrapper, `Gate false (N_i)`
   holds for every `i`; a gate cannot select one tag from the body of `W_i`.
2. Expand `Meter.root` at `W_i N_i` and calculate `mass (fee j) body`: the
   body contains the operator occurrence and the recursive two occurrences of
   `x`, so a free/paid root may charge duplicated argument work.
3. Check `h=2` and `h=3`: the number of leading lambdas in `N_i` determines
   whether the final `W_i N_i` is an allowed zero root.  A boundary case that
   changes the gate status refutes a uniform all-`h` claim.
4. Even if the gate is repaired, test arbitrary beta spellings and the lower
   claim for a target `C y`; a proof only for the canonical spine is not an
   ordinary minimum proof.

## Stop condition

Stop on a syntactic disproof, an exact fee countercalculation, or a checked
conditional lemma.  Preserve all Lean stdin scripts and logs here; no repo or
public edits.

---

# Replacement candidate: hostile verdict

28 December 2026. Private exactattack scratch; no repository or public edits.

## Verdict

The replacement does not yet establish a tag-specific free last step.  With
the actual `Bill1.src` gate, there are only two possibilities:

* If the delayed operands `N_i` all have the intended two-leading-binder
  shape, then `Gate false (N_i)` holds for **every** `i`, not only for `j`.
  The gate observes the whole operand and cannot inspect the tag in the body
  of the one-binder operator `W_i`.
* If the stated `lambda w. w N'` layers are read literally, every `N_i` has
  only one leading binder (the body starts with `w`, not with another lambda),
  so `Gate false (N_i)` holds for none of the rows.  Then the claimed free
  `W_j N_j` step is unavailable.

The same issue appears at the selector: a projection `S` selecting one of
`k+6` arguments has at least two leading lambdas, so `W_i S` is a free root
for every `i` whenever that redex is exposed.  It cannot be the unique
exceptional row unless `S` is encoded in a different, explicitly checked
shape.

## Exact Lean checks

`replacement_gate.src` proves, against the actual definitions,

```lean
shape : (∀ i, ∃ u, N i = lam (lam u)) → (∀ i, Gate false (N i))
```

and that any one-binder operator applied to a `Gate false` operand has a
`Pulse false` root step.  It also proves the fee calculation for three copies
of the bound argument:

```lean
mass (fee j) (x · x · x) = j + j + j.
```

This is the relevant shape of `W_i`'s `x` occurrences (operator occurrence
and the two occurrences in `(x I^k x)`).  The canonical argument `N_i` is
normal, so the fee is zero on that particular root; an arbitrary beta-spelling
may have positive argument cost, however, and the lower-bound proof must
carry the factor `3*j` rather than a single `j`.

Command, from the formal worktree, passed with exit 0 (`LEAN_NUM_THREADS=1`,
`-DwarningAsError=true`, `-j1`):

```sh
cat Bill1.src replacement_gate.src |
  lake env lean -DwarningAsError=true -j1 --stdin
```

The earlier one-binder `Q_i = λp. p (tr (encode C)) e_i` check also passed:
`q_not_free : ¬ Gate false (Q C e)`.  Thus the original Q-based exceptional
row was syntactically impossible under this gate.

## Remaining ordinary-price status

The ordinary bridge in `Turning.src` remains valid with the current
construction: `seeing` gives an upper bound `h+2`, and `margin` uses
`cascade (erase (read F))` to move the decoder to the unrestricted side.
It does not prove exact `h`.  For the replacement, the claimed lower bound
still needs a lemma covering arbitrary beta spellings and common targets
below `C y`; the existing `Slow.spent` only forces cost when the left endpoint
is an abstraction.  Therefore the replacement is **not proved** for all
`h ≥ 2`; the syntactic gate claim is refuted as stated, while the ordinary
exact-price claim remains open pending a repaired selector/gate and a full
spelling-independent lower argument.

## Evidence hashes

```text
replacement_gate.src  2dc2e4fa9edf299b6fda3a2885b1561bc83e13dd2bcbb41dd778429657f4bee6
replacement_gate.log  62e624dfdae2bc34d4c65dac16762a164ef28fc2bee8c609485ff4aed7db81e0
qgate.src             63e51911395b089b15e7ec2ab6825c1e9612e2df9e7fe80c97bf0f09eae378df
Turning.src           cc5b4d5e792f4718650a75ab3030fbbe8cac80b46430ed94b260468f8467deee
Turning.replay.log    9e3c2a4ddddba36f6bf264018338fad390d1b4fcee89fe23cf5315d9c1b76ec9
```

---

# Discount28 gate: independent verdict

28 December 2026. Private `exactattack` scratch; no repository or public
changes. This review keeps `verdict.md` and `replacement_gate.src` as the
negative control for the old two-leading-binder gate.

## Primary verdict: PASS for the revised gate, conditional on its explicit inputs

The actual gate in `Tiers.src` is not the old syntactic gate. It is

```lean
Gate b n := b = true ∨ n = pi ∨ (∃ x, n = box x)
                 ∨ n = ren Empty.elim e.pick
```

where `Promo.pick` is required to be normal. This gate can select one delayed
row because the selected seed is an explicit fourth alternative, while the
other rows are ruled out by the `addTag`/`driveInj` argument. The old verdict
therefore remains a valid negative control only for `Meter28.Gate`; it does
not refute `Discount28.Gate`.

## What is actually checked

The following all compile in `Tiers.src`:

* `Gate.rename`, `Gate.subst`, and `Gate.keep`; the selected-pick branch is
  preserved under reductions because `Promo.rigid` supplies normality.
* `Clock.chargeI`: `I` is never a free operand.
* `Clock.addTag` and `Clock.chargeSeed`: under
  `grant a j F`, `add n (drive (layers a) i F)` is not a free operand when
  `i ≠ j`; the proof separately excludes `pi`, every `box`, and the selected
  pick.
* `Clock.order`/`March.strip` and `Clock.lastStep`/`charged`: any discounted
  path from row `i` to a reduct of `classifier c` pays `a+1` when the selected
  promo row is `j ≠ i`. `Meter28.Exact.reached` supplies the required surface
  condition, and `pending` rules out the unchanged source endpoint.
* `Scope.cheaper`/`excludes` give strict descent in the left budget; `Scope.floor`
  therefore proves `¬ fullAt F a (delayed a i F)` for every `i` from a
  `Printed c a` witness.
* `Clock.upper` gives `fullAt F (a+1) (delayed a i F)`, so
  `Scope.conditionalExactPrice` (the private readback theorem in
  `verdict2.src`) verifies the exact ordinary interval `[a,a+1]` under
  `Printed c a`.
* `Scope.multitude` then gives infinitely many pairwise inequivalent fixed
  classes at that exact price whenever `a > 0` and `Printed c a` holds.

Private readback checks passed:

```lean
selectedSeedFree
otherSeedCharged
conditionalExactPrice
```

The last theorem compiles as

```lean
fullAt (classifier c) (a+1) (delayed a i (classifier c)) ∧
  ¬ fullAt (classifier c) a (delayed a i (classifier c))
```

for every `Printed c a`; no unmentioned positivity premise is used there.
Positivity is needed by `Scope.multitude`/`different` because `chosen` uses a
strictly positive cascade budget.

## Assumptions that remain assumptions

This is a conditional theorem, not yet a solution of the unrestricted TLCA
question. The unresolved inputs are explicit:

1. `Promo` is an auxiliary parameterized calculus. The separation argument
   quantifies over all normal picks, and `grant a j F` is chosen externally
   for each comparison. This is valid for the stated auxiliary construction,
   but it is not itself a closed lambda term or an operational oracle.
2. `Printed c a` is a substantial coverage hypothesis: every literal endpoint
   must have one `U` with a zero-cost comparison under **every** `Promo` and a
   classifier receipt at cost `a`. `Stream.printed` derives it from a `Docket`,
   but only after assuming the `Table` and `Program` structures.
3. `Table.valid/covers` and `Program.even/odd` are not constructed in this
   file. `Stream.spectrum` is therefore conditional on those structures (and
   on the existing `Links`/`Stages` lemmas used to build the docket).
4. The proof establishes the exact ordinary price of the generated family
   only at the thresholds supplied by `Printed`; it does not show that an
   arbitrary classifier or arbitrary finite fixed-point configuration admits
   such a `Table`/`Program`/`Printed` witness.
5. The Lean declarations retain the standard `propext` and `Quot.sound`
   dependencies (and `Classical.choice` in `chosen`, `multitude`, and
   `spectrum`); no `sorryAx` appears in the replay output.

## Independent checks and evidence

Command from the formal worktree:

```sh
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin \
  < "$TRIALS/Tiers.src"
```

Exit code: `0`. The same command with `verdict2.src` concatenated also exits
`0`. The replay output lists the relevant theorem dependencies and no errors.

```text
Tiers.src           ddf700a6dba637347e97f01b4400441e6a93eb72344c130c4e5f0f86ac77398b
Tiers.replay.log    57c80b855d07223ec6ff44f950615d15719d4ad96fe94a65dccdfe6acc81f9df
verdict2.src        438755207336bce91998035ccc259d566d89584a4a6ea28fe1fc1ddfce15fe04
verdict2.log        57c80b855d07223ec6ff44f950615d15719d4ad96fe94a65dccdfe6acc81f9df
```

Bottom line: the revised gate and its charged-row descent survive the hostile
check. The result is a real conditional exact-price/multiplicity theorem, but
the construction of the required `Table`/`Program` (or an equivalent proof of
`Printed`) remains the bridge to the full TLCA25 problem.
