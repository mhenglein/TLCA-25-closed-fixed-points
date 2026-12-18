# Review of the transport and period tests

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7841302118) · [Note](../notes/transport-signs.md) · Base 8bd13b1a1a8c65aac78046579fd62625d5f41989 on codex/tlca-25-20261214.

**Result.** Ordinary arguments for a classifier on every fixed input with no computable extension even to a single higher power. The state comparison on divergence passed a Lean stdin check. The independently reviewed precomplete model uses names. No proof of a finite nontrivial count for any λ-term or of its impossibility.

## Dependency and challenge record

* A separate reading caught that the first group construction was exactly [A014](../research/approaches/A014.md). The [issue correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7841595369) precedes the new tests. Only the finite-group criterion and separation, the specific cover and the applications are at issue here.
* Independent work first used a different cyclic tuple and two endpoints for each length. The final version uses one shift on a single argument and the same points at all lengths. A proposal to force the update by examining a program applied to three probes was superseded by printing the binder itself. Enumerating all loose fields with the right update also works for separating the endpoints, at the cost of extra positives. The syntax fixed point instead controls the exact binder. The enumeration includes every state without waiting for a computation to halt.
* The display was checked independently against reductions under unsupplied binders. The terminal supply is counted separately from the opening. At a ready join after i openings the next states agree after i+1 updates. Only the edge into the tail of a cell has positive width, which leaves the preliminary supply neutral. For returns at m the shift is m and the second comparison uses 2m cells. Advancing to a multiple of m after extracting the terminal state recovers the original phase. This also checks the direction of the inverse periodic action.
* Two readings checked the open slot test. A mask can damage a first operator's print and duplicate data there. Rejecting all such damage would not be justified. Keep those outputs as arbitrary slots until after the first complete wave. The right tail at a terminal forces the supplied controls before the child is examined. The use of spine numerals matters for this argument, since a Church successor can erase damage at zero. All pair entries are promised to have binder reducts, including the λz-wrapped wait at divergence. No promise about the open head before projecting through substitution is assumed.
* Another review checked the precomplete construction, in particular the order of the chart map and the values fixed before a ray acquires outgoing instructions. The old transport can be unsuitable even when each permutation has the correct cycle counts. The parity control shows why the construction can change it.
* The first extension of the delay bound to arbitrary zeros failed. A separate checker proposed the three-selector test, and the final trace uses an explicit normal guard code for it. The path back to the exact source is by weak-head steps. A cycle using only arbitrary internal reductions would not prove the zero property. The Ω argument marks R before the program argument, even when an opening precedes supply. The separate full-fibre obstruction uses an open, locally bound name in the list slot. Closing it early would erase the distinction.

## Reproduction

From the repository root with the pinned toolchain available, run these commands.

```sh
python3.12 -B experiments/transport-signs/trace.py | diff -u results/transport-signs/check.json -
cd formal
python3.12 -B ../experiments/transport-signs/trace.py --stdin | lake env lean --stdin
```

[Source](../experiments/transport-signs/trace.py) · [Recorded output](../results/transport-signs/check.json). No randomness. Python 3.12.4 and 3.13.13 agree. There were 2,186 contractions checked both by de Bruijn indices and by fresh names. All 77 residues at lengths 2 through 12 checked the local update and the two-step display with an arbitrary free list operator. The 33 discard tests used three constant results. The eight delay controls use h = 1 through 8. The actual estimate fails at h > 1. The local mask tests replace each possible subterm of the two first operators at two indices by either a free letter or a free head with one operand. For E(t) = L(t) = t I they compare the immediate complete block syntax outside the new slot, before normalizing successor indices. They check 32 masks inside prints and 352 others. They do not search unbounded joins or test arbitrary interpreters. The 675 finite permutation tests compare cycle decompositions at powers 1 through 45 for the 15 nonempty subsets of {2,3,5,7}.

Lean 4.33.1 checked **rotates**, **period** and **residues** in FrontierResearch.TransportSigns on stdin, reporting only propext and Quot.sound. The first applies λz.x(z I) in template form to the state with an arbitrary lifted waiting head. The second checks conversion after adding m to the stored index. The third takes a waiting head with no abstraction reduct and an arbitrary β equality between two displayed states using that head. It concludes equality of the two indices modulo m. The proof factors arbitrary reductions to their original endpoints and reads the last operand. These tests do not formalize the general display search, masking, recursion theorem, transports or counting argument. No Lean module or PDF build was added.

SHA-256

```
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
6e0d7963ad6ca67f66c60e843a7cf3eda07424ccdfb89a7d7306bc7eaca304dc  experiments/transport-signs/trace.py
a390c55d8038aefcecdcefab4da2cd902c89c80631e88191782764dbadf06330  results/transport-signs/check.json
```
