# Range tests and the fixed count

22 December 2026 · [Current question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Research index](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-7930967385)

## What changes

The decisive test is at one image F v, with no restriction on the closed argument v. For any proposed rigid closed marker A, ask if **every** reduct of that image has a further reduct omitting A. Even a recurring obstruction that disappears and reappears qualifies. A closed zero means a term with no abstraction reduct.

* If the range contains a zero, this test at **any** input gives one or infinitely many fixed classes. The [cofinal proof](covered.md) gives an explicit injection when the open head diverges and the input cannot disappear. It tracks two histories at the same endpoint, even when the first marker changes. The [one-sided proof](left.md) still works for some open hypotheses where the closed test is unavailable.
* When every reduct of one open template retains its free input and never applies it, the same test gives infinitely many classes even for abstraction outputs. See [passive inputs](passive.md) for the application to the actual Meeting prefix template and a counterexample to removing the condition.
* [The exact mask test](criterion.md) asks when a range hit forces a root input head or a closed reduct, for **every** hitting operator. Testing one variable occurrence at a time, under its original binders, on every reduct suffices. For recurrent targets only the original term is needed. [Finite recognition and rotations](examples.md) separates this question from the count. Even the routing words which fail this open test force one or infinitely many fixed classes on a hit, by permanent omission of I.

The older [one-power result](../one-power.md) quantifies over eligible exterior programs and sufficiently late powers. Its conclusion for those programs is distinct from this first-image test. A printer can realize permanent displays. Occurrence alone does not force any of these copies to be the one recursive child carrying the actual input. Nothing here rules out a finite count greater than one in general.

## Evidence and reviews

[The original Ω check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7931322940), [full leaf input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7932135516) and [subtree projection input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7932635162) give the exact Lean sources. These tests use the definitions on [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c). The universal draft and that revision have different formal trees. No equivalence of the two libraries is needed. Use Lean 4.33.1 from the specified revision's formal directory with the imported modules built.

```sh
lake env lean -DwarningAsError=true -j1 --stdin < "$scratch/combined.lean"
lake env lean -DwarningAsError=true -j1 --stdin < "$scratch/cleanTest.lean"
```

Both final inputs passed, with SHA-256 values `0875d9a5ed457d4501bdaa1a0f98bd533e313ef184a47ab56e839d17b3ebb33a` and `bfb95ae82366af081f91fe453dd755c3201e5d8a2388986bca72d619fd3f2727`. The first gives twelve axiom reports using subsets of propext, Quot.sound and Classical.choice. The latter three declarations use propext. An intermediate projection test referred to a missing congruence lemma. Rewriting the two induction equalities directly fixed the elaboration error.

* The first test checks the open criterion including the single-leaf reduction, the recurrent simplification and its pointwise version. Its import of the open Ω argument is included in the input.
* The second proves that a literal closed subtree outside the operands of all free input spines survives a mask. It also checks the projected cofinal omission and the specialization to passive templates. It places no rigidity assumption on the subtree itself.
* The count from the two-colour argument, the visible and nonrigid extensions, the rotation analysis and the general pointwise splicing argument are ordinary mathematics. Two separate reviews checked the cofinal proof and the passive-input proof, including steps under the partially supplied binders, the two distinct colours and the issue of temporary occurrences in printed data. The visible convention uses [this exact text](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/notes/route-c-visible.md).

## Finite controls

From the repository root, using Python 3.12.5 with assertions enabled and no randomness, run

```sh
cd experiments/astra-dec21/masks
python3.12 -B recognize.py
python3.12 -B driver.py
python3.12 -B decoy.py
python3.12 -B passive.py 9
python3.12 -B independent.py 300
```

* [Recognition](../../experiments/astra-dec21/masks/recognize.py) refutes both the closed-site-only and initial-spelling-only shortcuts. It checks full finite graphs where specified, including single contractions under binders, with a 50,000-state cutoff. No such cutoff was hit. The separate finite word tests give 1, 4, 18, 96 and 600 passing homogeneous words at k = 1 to 5. Of 64 mixed last-head triples at k = 2, 33 pass. The 37 Ω masks include the unchanged spelling. The second rotation passes all 2,211 bare masks, while 26 fail for the contrasting target.
* [Driver](../../experiments/astra-dec21/masks/driver.py) checks six templates with two reducing tags through depth seven, including a control where the first unfiltered marker gives the wrong answer. [Decoy](../../experiments/astra-dec21/masks/decoy.py) follows a transient Ω through 665 states at depth at most ten, allowing 500 head steps for the return test.
* [Passive](../../experiments/astra-dec21/masks/passive.py) checks four templates, depth nine, size at most 300 and a 40,000-state guard. Every positive control t against I t met. The eraser example had a join for the two different normal tags. The three other bounded searches found none. The latter outcomes are UNKNOWN beyond their bounds.
* [Independent search](../../experiments/astra-dec21/masks/independent.py) implements de Bruijn reduction separately. All 1, 8 and 81 routing words at k = 1, 2 and 3 were consistent with the criterion. It tries up to 200 leftmost steps, then breadth-first search with cap 300. For 0, 2 and 30 words respectively at least one leaf hit that cap. A capped search without a positive witness is UNKNOWN. On seven additional recurrence tests all states reached through depth four returned within the 4,000-state search limit. The two tag readings succeeded on 10,864 and 6,021 states for the routing example, then on 4,000 and 4,001 states for the visible example. Reading the first plain I in the decoy example failed on all 2,000 states. These checks test the proofs at specific inputs. They give no general negative inference about joins.

The first useful falsification of a proposed improvement would be a printer where closed universal data occur off the input path. An argument using the actual free input must show how to locate it despite such a printer.
