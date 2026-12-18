# Review of equations on functions

18 December 2026 · [Note](../notes/function-squares.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7837704241) · [Finite-depth question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7838438943) · base `e7b900587e0ce67318a4547e12f9b1561c0a2cc7`

## Proof checks

* An independent reader checked the two forms of finite approximation and the periodic argument. In the mixed contraction J consumes J,Q,Y₂,e,(J J),Q,Y₁,d. The new call remains as a separate operand. Cutting the inside layers first leaves a nonlocal Wᵢ at each marked site. There is no uniform-depth premise. In the periodic argument even one proper subterm of a marked application has at most one free z. Arbitrarily deep reduction in the V fields cannot change that. The two reading depths must be aligned with the period, which can be done after both erasures.
* The unrestricted L claim originally suggested uniqueness. [Correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7838313011) and §2 give the counterexample. Rechecked the dependencies. The conclusion for (1) uses the additional diagonal argument at I. The requirement for several copies in §4 uses the orbit identity specific to (1). The numerical and redex conclusions in §5 only require the two stated forms of dependence in addition to (1) and finiteness.
* A second reader checked §§4–5 including the possibility of buried left calls. The field grammar has only the two recursive halves of G G, the stuttering Ω and pending binders as possible competing structural redexes. Restoring U works separately for each edited field. The left depth threshold is chosen on the original join. A right depth bound may be chosen **after** any proposed erasure. Reading right marks first swallows all left cuts inside them, so one must not try to match the two horizons.
* A third reader checked the grammar and the exact count. No pending stream operator uses free z, including those exposed by reducing below a binder. The zero leaves can contain any closed payloads. Only the redex with free z in each child is excluded. The opening scope was narrowed explicitly to (1).

## Replay

Python 3.12.4, Lean 4.33.1, single thread. [Source](../experiments/function-squares/trace.py) · [Expected output](../results/function-squares/trace.json). From the root with the pinned toolchain on PATH

```sh
set -e -o pipefail
python3.12 -B experiments/function-squares/trace.py | diff -u results/function-squares/trace.json -
cd formal
export LEAN_NUM_THREADS=1
python3.12 -B ../experiments/function-squares/trace.py --stdin | lake env lean --stdin
```

**Lean stdin.** The three checked results in namespace `FrontierResearch.FunctionSquares` use the actual term syntax and reduction.

* `endpoint` checks every finite reduct of D_Y D_Y z. Its right child is a reduct of an iterate, at a depth determined by the weak head path. It uses `WeakHead.factor`. The two possible stops are proved from the written λ-terms. There is no normalization hypothesis, even for open Y.
* `retained` transfers exclusion of every term renamed by a map f from all iterates to the whole orbit label. Use the embedding of the alphabet omitting z.
* `axes` checks the open exact equality in §3 for arbitrary decidable variable alphabets, using the projection lemmas from `Recurrence`. Each of two substitutions fixes all variables except its own selected one. The closed answer is preserved. This combines the extra variable in [the earlier check](argument-shift.md#lean-stdin) with the exact equality in [the two-variable version](delayed-names.md).

All three report just propext and Quot.sound. The marking arguments, constructions of the substitutions and classification are ordinary proofs.

**Finite controls.** The test replays 20,723 contractions using de Bruijn substitution and an independent fresh-name implementation. It checks 41 endpoints including mixed halves, the decoder with a free next reading, open and divergent fields, simultaneous use of a row at z, and stream advances under pending binders. The unrestricted G = I control has distinct fixed constants, including a divergent example. It also tests loss of the orbit input after replacing the function by a constant. Three searches through seven contractions from specified application trees with Ω and streams give 54, 1,750 and 813 reducts respectively. Each retained z and avoided a redex with z free on both sides. Two positive controls test the predicate. These finite searches do not establish an exclusion at arbitrary depth.

Initial target-guided reductions stalled at an identical orbit operator, overshot a K input while decoding, and tried to recover an earlier stream tail after contracting under its binder. The driver now forces the first orbit step, removes decoder guards in specified order before using the decoded function and compares the advanced stream to a later tail. Any uncompleted 300-step target search still raises an error.

SHA-256

```
0cfe2ea92037e82282795fb1c9db11bd912ce859e035f3f1b97ad09ce4c53c12  experiments/function-squares/trace.py
732da804327933a55059c9ba6ec6d6be6e4569a2327f78bb5945771559c7dfc4  results/function-squares/trace.json
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
```
