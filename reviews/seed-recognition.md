# Review of recognition on the periodic promise

17 December 2026 · [Proof](../notes/seed-recognition.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7814031343) · codex/tlca-25-20261214 from 76132ace854615d2fd1e3eb983284206d06c32fc. Clean reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Dependency and failure checks

* A cited result for the coupled two-list operator already isolates a single class in the fixed promise. The new procedure handles a computable infinite family at all least periods in one single-list operator. The finite cutoff in §1 needs an actual written comparison, with no optimality condition. Lower and upper prices are compared at iteration nms so the two fixed conversion costs disappear.
* The simpler rigid one-step case uses [Splitting heads](../notes/splitting-heads.md). An attempted reduction to finite storage of pending arguments did not give a general bound. The test here moves the display terminal to T D Q to put both relevant binders at the same redex. We need the original operand edge even if its source argument was still being evaluated. The ordered history estimate is independent of the additive interval calculation.
* An independent adversarial review of §§2–4 checked the fresh-variable replay, the marking of closed pending applications, the second d in a premature opening, and the use of the bound 2H. The corresponding claim in §2 was narrowed explicitly to tag-0 slots. Other tags can have normal second fields. A mark on a completed call after Q arrives would not cover all the paths tested below.
* A separate review of §§1, 2 and 5 checked the arity at the stop, stability of a stalled head under closing substitution, and the preservation of the selected operand when the initial stage prefix duplicates its arguments. For a named input one must supply a finished form by a comparison to a literal layer. There is no need for an unlisted slot on that input. The mark argument for the selected operand only needs uniqueness on the orbit.
* All the λ-calculus and computability results here are ordinary proofs. They use the normal list machinery, exact factorization, ordered histories and noncrossing cited in the proof. They do not rely on the survival of any specific printed swap. The conclusions are for the given schedule. The use of unlistedness prior to changing the schedule is the outstanding obstruction to the proposed two-class application.

## Reproduction

From this checkout, using the pinned Lean environment with one thread

```sh
python3.12 experiments/seed-recognition/trace.py | diff - results/seed-recognition/check.json
cd formal
python3.12 ../experiments/seed-recognition/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Script and stdin](../experiments/seed-recognition/trace.py) 5206146657ce62e54f8f355cb4fccff6c70c68983292fa57a7667c7b3ce262c4
* [Projection](../experiments/gate-intervals/trace.py) a5bf149eaa88fa265b250481f0d5ed890ab91db58a3b89e304ba82b63a18d8b0
* [Evaluator](../experiments/regular-separation/probe.py) d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
* [Independent contractions](../experiments/fixed-descent/control.py) 1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
* [Results](../results/seed-recognition/check.json) 268643758fba800ceac03726d2ce79bfc08cf0a25fcb8cb37f1bcf16994a6958

Python 3.12.4 PASS. Six controls use the controller with a short code for λx s.s x, h = 1,4 and depths n = 1,2,3. Compare the ordinary reductions with n recursive openings **before** supplying the first Q. Both take 88n or 91n steps according to h, 2,148 contractions in total. Each contraction is compared with a fresh-name calculation. For each pair the final node weights agree. The path to the final right D binder projects in both cases to the initial right D binder with all n units on its incoming edge. No intervals cross. These controls exercise early opening, without the full list.

Lean 4.33.1 stdin PASS. Do the price transfer inequality and translated interval constraint imply the claimed finite numerical bounds? SeedRecognition.cutoff and sumBound check these implications assuming their respective inequalities and noncrossing hypotheses. Axiom readback across the checks gives propext, Classical.choice and Quot.sound. The test does not formalize the λ-comparisons or classify any input.
