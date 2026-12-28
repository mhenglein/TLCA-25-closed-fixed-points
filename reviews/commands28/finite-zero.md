# Review of the zero-price base and an attempted direct induction

28 December 2026 · [Read the disposition first](finite.md) · [Lean inputs](../../notes/commands28/finite-replay.md). The following are dated working notes. Local filenames identify the original trials. Where a claim changed, see the disposition above.

# U18 bounded-tag obstruction

## Question

For the actual C021 classifier `F` (or its rigid coat), fixed closed `y` and
ordinary parallel-round budget `p`, is the set

`{ [t]_beta | exists u =beta t, X(F,u) ->^p Z <-* y }`

finite?  The left path is intended to contain exactly `p` ordinary parallel
beta rounds; the right path is unrestricted.  I will distinguish this from
`Meter28.Compare`, whose `Rounds p` permits free rounds under the protected
gate.

## First falsifier

Try to make one fixed `y` absorb infinitely many distinct tag payloads through
an erasing/duplicating C021 head, or through a root contraction followed by a
finite-depth context that forgets the payload.  If that fails, prove the
weakest protected-hole lemma: after at most `p` paid rounds from `X(F,u)`, a
residual carrying the tag has a finite weak-head skeleton; any common reduct
with a fixed `y` forces its protected tags into a finite list of beta classes.

## Evidence and limits

`lead/Fee2.src` replays successfully with `LEAN_NUM_THREADS=1`, `-j1`, and
`-DwarningAsError=true`; its `Surface.finiteActual` theorem proves the zero
budget case for the actual `X`, but does not state the positive-budget theorem.
The source's `Compare` is mixed/free, so a positive ordinary result must first
bridge ordinary `Par` rounds to the mixed relation without silently using free
steps.  The source exposes `W` tags and has `detects` for `W`, but no global
injectivity theorem for `X`; that is the main semantic risk.

## Stop condition

Stop with a proof, a concrete counterexample, or a precise obstruction after
five independent protected-hole/erasure probes.  Keep all scripts and logs in
this private directory only.

---

# U18 verdict: bounded ordinary rounds from one fixed source

## Result

`p = 0` is proved for the actual C021 head and its coat.  The positive
ordinary-round statement is still **OPEN/UNVERIFIED**.  I found no concrete
C021 counterexample, but the current formal result does not lift to `p > 0`:
the first paid root step lands in a stage-shaped application, not in an
exposed `W W` pair, and all existing finite-list lemmas stop at that boundary.

## Checks

1. `lead/Fee2.src` replays with `LEAN_NUM_THREADS=1 lake env lean --stdin
   -DwarningAsError=true -j1` (no Lean errors; only the expected axiom
   readback).  Source SHA-256:
   `bd295742ae95d490ed1dfff157c92258dc7e7e435f34dee00a745521bf3fca52`.
2. `p0_test.src` compiles against that source (same strict command, exit 0).
   `finite_zero` is the exact theorem
   `finiteActual -> zeroContact`: for `u =beta t` and a zero-budget protected
   comparison from `X(F,u)` to `y`, `Surface.zeroContact` gives `Seen F y t`,
   and `Surface.finiteActual` supplies a finite list.
3. I added and checked an independent `PaidRounds` inductive relation.  A
   genuine `p` ordinary `Meter28.Pulse true` path embeds into the protected
   `Trap28.Rounds p` relation and hence into `Compare p`.  This confirms the
   metric direction; it does not prove finiteness for the larger mixed
   relation.

## Five probes / obstruction

### A. Zero budget (PASS)

The compiled `finite_zero` theorem is the only unconditional finite-list
result currently available for the actual `X` family.  It also covers the
coat through `Mark.Chosen` and does not assume uniqueness of fixed classes.

### B. First paid round (PARTIAL)

If the first ordinary pulse only reduces the two `W` children, `half` puts the
endpoint back in `W(F,m) W(F,n)` and the zero-budget proof applies.  If it
contracts the outer root, `Call.out` gives the stage-shaped endpoint

`G F (W F n) m · X F n`

(up to the two child reductions).  This endpoint keeps a protected operator
and a boxed tag, but it is not `Seen`, so `zeroContact` cannot be invoked.

### C. Existing projection boundary (BLOCKED)

`Call.peel` can extract a smaller price only from
`Red (F · y) z`, together with a `Frame` for the C021/coat head.  U18 gives
only `Red y z`; arbitrary `y` need not be easy and need not have a right
comparison to `F y`.  Therefore `peel`, `cheaper`, `limit`, and `Book.shape`
do not establish U18 as stated.  Adding `easy F t y`, `y : End c`, or a
classifier-injectivity hypothesis would change this.

### D. Generic erasure control (NEGATIVE CONTROL)

For an unrestricted operator `F`, a constant head can erase the `W` payload
after the root.  A recursive source can then enumerate stage-shaped endpoints
at one paid root round.  This does not refute C021, but it shows that a
protected-hole lemma must use the actual stage/coat syntax; `W` injectivity,
confluence, or fixedness of `X` alone are insufficient.

### E. Actual C021 kernel (RISK, not a counterexample)

C021 identifies inputs through the infinitely indexed pairs
`entry c k ~ twice c k`.  A self-referential `Data` could in principle make
some `X(F,u_k)` entries, but the required common reduct appears to require
advancing the stage index, and hence may have unbounded ordinary cost.  I did
not claim this construction: the missing theorem is exactly that bounded
ordinary cost forces only finitely many such early indices/ancestors.

## Review of the new canonical-tail proposal

The proposed rank-`p` replacement of `D D`, followed by a canonical stage head
and an unbounded deterministic right tail, is a promising route to the missing
lemma.  It should be stated as a separate `BoundedAncestors` theorem with
quantifiers over arbitrary closed `y`, all ordinary `p`-round paths, and all
right reductions.  The proof must still discharge four points:

* replacing `D D` by rank-`p` constants must preserve a *forward* witness,
  not merely beta equality;
* arbitrary reductions inside `c.e`, `c.s`, `c.d`, and the tag cannot create an
  untracked weak-head stop;
* a permanent application stop under a pending binder must still expose a
  finite earlier payload list;
* nested stage tails need a uniform rectangle bound after `p` rounds.

The `Stages.stopBudget`/`Travel` and `MeterProject.descend` lemmas look like
the right formal interfaces, but no theorem in `Fee2.src` currently combines
them with a finite ancestor list.  Until that combination is proved, the U18
claim is a strong proof sketch rather than a checked result.

## Implication

Do not use “bounded ordinary hits from every fixed `y`” as established.  A
safe handoff is: p=0 PASS; p>0 requires the canonical-tail/weak-head ancestor
lemma, or a narrower right-side hypothesis such as `easy`/`End` that lets
`Call.peel` apply.
