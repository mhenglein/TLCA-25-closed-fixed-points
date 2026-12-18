# Review of separation and the binder return

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7847493918) · [Proof](../notes/binder-return.md) · branch `codex/tlca-25-20261214` from `ece134d48bed0f660a7dd65271b2ef0a19c93958`

**Status.** Ordinary proofs of separation, the history construction and uniqueness through maps satisfying (1). The representative question for ordinary syntax is settled negatively for any proper nontrivial congruence. The unrestricted fixed count is open.

## Dependencies and attempts to break the proof

* Early tests used [literal returns](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7847574521) and [a bound on the binder prefix](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7847641335). The latter would leave precisely the infinite prefix of the motivating example. [Reversing which argument waits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7847671383) removes both restrictions. The first clause of (4) is used only at K a. The second is used under a binder. Agreement on all closed instances of the second is insufficient for that step.
* An independent check of the single-map version confirmed that surviving marks keep the immediately applied operands, even after substitution and reduction under binders. At a common late stage any remaining strict nesting of **operators** would place a closed zero in a proper subterm of the stage. This is special to the chosen wait. An arbitrary zero, for example Ω Ω, can contain a proper closed zero.
* A second reader checked (3) and the history argument. The numerical program simulates only a bounded time before passing to the next stage. At an actual certificate the orientation fixes a total response procedure. The computation of S on the positive side may take arbitrarily many stages. If a proof of equal labels arrives first the ordinary branch can win. In a permanent wait both searches must fail. This reader also suggested testing all pairs from a finite list to obtain avoidance of every listed class by every observer fixing two of them.
* A fresh reading of the complete proof passed §§1–3, in particular application of the recursive printer to the theory with (6) and the first exceptional slot argument, including time zero. The restriction to **one concrete encoder** built with that theory matters. No statement says an arbitrary fixed theory comes with a representative selector. The more general exclusion for encoders satisfying (1) needs no effective theory at all.
* The reference to [Selinger §3](https://www.mathstat.dal.ca/~selinger/papers/cmaa.pdf#page=8) concerns the proof of Theorem 3.7 there. Its fixed point unfolding and change of body suggested (5). The open equations here are certificates on a specific wait. No Mal'cev operation on λ-terms is assumed. Searches for previous results on λβ selectors, retractions, fixed counts and congruences were inconclusive on priority.

## Reproduction

At the repository root with Python 3.12.4, then using the pinned Lean 4.33.1 with one thread

```sh
python3.12 -B experiments/binder-return/replay.py
cd formal
python3.12 -B ../experiments/binder-return/replay.py --stdin | lake env lean --stdin
```

[Replay](../experiments/binder-return/replay.py) has SHA-256 `d69ade73cae5061e029c88cb4d98d1ae79e8e176f37c7080f0cc02f79ad4a6ff`.

```
{"nested_pairs": 4, "open_arms": 8, "stages": 8}
'Twin.direction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Twin.incompatible' depends on axioms: [propext, Quot.sound]
'Twin.exclusive' depends on axioms: [propext, Quot.sound]
```

**Finite controls PASS.** Two implementations of substitution replay eight transitions of an always-fail controller on one counter. A separate join has the right call inside the operand of the left call. For v taken from I, Ω, Ω I and t Ω, use u = Ω(t v) and observers copying under a binder and dropping one more occurrence. Check the two open equations and independent advances of the two operator groups. These are controls on lifting. The observers need no prescribed fixed classes. The test does not implement the universal simulator or infer any β-inequality from a search bound.

**Focused Lean stdin PASS.** Does the reply calculation require η or replacing an operation just because all its closed values agree? `Twin.diagonal` proves the identity with μ in β using the indicated closed instances and open arm. `Twin.direction` chooses one of two directions satisfying the mathematical inequality in (3). Effective search on a certified input is a separate ordinary argument. `Twin.incompatible` checks the two-reply alternative with no choice axiom. `Twin.exclusive` checks the contradiction from (2) and (1) after postprocessing. None of these checks constructs the waits, lifts markings or verifies the full history and congruence applications.

**Next test.** Examine whether an exhaustive fixed list can force a nontrivial congruence into the kernel of an observation retaining two recoverable answers, possibly after a change of representation. A classifier of the promised fixed inputs need not have either property.
