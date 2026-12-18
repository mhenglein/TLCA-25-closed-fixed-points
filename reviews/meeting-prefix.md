# Review of the tagged meeting argument

18 December 2026 · [Note](../notes/meeting-prefix.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7825982265) · base 12d32fdba2a6dcb23dc1869921d7794a86c6ee89, branch `codex/tlca-25-20261214`

## Proof checks

* **Scope.** The implication is for a finite certified walk, any display from its U, and any finite number of matching choices with that prescribed route. Agreement uses a labelled common completion. Neither mere equality of payloads nor an unlabelled join determines this agreement. Fixedness at x and reduction on the list arm supply all auxiliary slots. The exact count for the total schedule still depends on separation.
* **Changes of method.** Following the two displayed terminal occurrences through a join failed without uniqueness. Agreement of every choice, a search bound taken just from the local proof, and a raw activation price paid only once all leave the late split unresolved. Following the first shared field after the selected wrappers gives a rigid position. Its tag must come from the right half on both arms. The two canonical openings on the short arm and one on the long arm are specified before joining.
* **First independent challenge.** A read-only checker of the tagged projection, early cut and noncrossing argument found no blocking defect. It required the labelled open-variable join for a single opening and sharpened the original 2d+2 threshold to d+max(0,d−M) for two splits. The proof now allows m splits. A shorter display after projection need only preserve a smaller finite prefix. If it fell short of m altogether, a literal application would face an already exposed abstraction at its own position.
* **Second independent challenge.** A separate reader checked the amended proof including the one-seed control. It supplied the explicit stream unrollings, confirmed that the guard must include the whole tag and installed generators, and distinguished a lower bound on agreement from the exact split index. The control is a family indexed by the proposed bound. At the seed the contribution is 10+min(2n,1+h), so discarding the second option needs the global threshold inequality first.
* **Dependencies.** These are ordinary arguments using the cited root test, early cuts, additive transport, ordered history descent, noncrossing, threshold and installation proofs. The checks address their use and the changes to their hypotheses. They are not independent formal proofs of those earlier results. The argument would fail if a mere presentation convertible to a chosen slot were substituted for its actual restriction.

## Reproduction and limits

Use Python 3.12.4 from the repository root.

```sh
python3.12 -B experiments/meeting-prefix/trace.py | diff -u results/meeting-prefix/check.json -
```

The [program](../experiments/meeting-prefix/trace.py) uses the exact D and compiled two-pass code with the small body λe x a.a e (a x). It checks each β contraction against an independent fresh-name substitution. It projects the path to the last visible tag through one to three openings, successive or performed under the waiting binders. The path ends at the operand D of the original call with all internal widths on its incoming right edge. The [run](../results/meeting-prefix/check.json) has 592 steps per opening, 7,104 contractions total. The bounded numerical cases cover 4,896 triples and three instances of the late-split costs. They do not run a self-referential list or decide the count. No random inputs.

With the pinned Lean 4.33.1 toolchain on PATH and LEAN_NUM_THREADS=1 run

```sh
cd formal
python3.12 -B ../experiments/meeting-prefix/trace.py --stdin | lake env lean --stdin
```

A first attempt used the reserved word `prefix` for a declaration. Renaming it gives PASS. `MeetingPrefix.sharedPrefix` takes the negative walk and short-projection disjunction as hypotheses and proves the stronger inequality. `weak` derives the slope bound. `firstExit` checks iteration of the cost recurrence. All three print only propext and Quot.sound. These are arithmetic and abstract induction, with no kernel claim about residuals or the λ-terms.

SHA-256 for the script and output respectively

```
82213354dcab8cc7971c4b3d72b5da84f48ff529abf033099f55f9bf74702516
747b63b5fe16cd542b12ef7e94c31184c874f8d22e5d91743986a178683deb75
```

**Open.** A trial can be locally valid while relying on a prior unfiltered seed. Does charging for every activation with every negative certificate exclude a cycle of such uses?
