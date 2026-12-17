# Review of the closed image test

17 December 2026 · [Proof](../notes/closed-images.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7812905959) · codex/tlca-25-20261214 from eb9120ba6dcd352eed04899769da136fb974a430. Clean reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## What changed in review

* The initial question concerned one H presenting a whole power. The Ω probe at H gives a visible input chain. A reviewer pointed out the need to verify the action of **every inner field** on all closed terms. At a named point different choices might otherwise enter a release. Section 5 now uses a separate selection at each depth.
* Two independent attempts at transfer also obtained the finite cover for arbitrary closed preimages. It is essential that variation excludes each individual named test. An open need of the variable alone is insufficient, as the anchor modification shows. The product in §5 also obstructs a stronger claim under transport. The conclusion for arbitrary chains uses composition of the two pairs of maps.
* In checking the large tree at an unsolvable hit we previously used head normalization of every proper control. A solvable replacement can affect even a program printing a pair. The new dispatcher forces its normal body before use. The independent test checked sharing of the supplied program, inherited binder references, left subspines, the demand on the last numeral and finite syntax generation before self-reference. Literal restoration begins at the first weak-head binder. Only convertibility is needed at an arbitrary join.
* A separate review of §§2 and 4 checked the generators and terminal expansion. The right tail forces a second use of g even if a first operator introduces a damaged print. Merely testing the dispatcher in isolation would leave this step unjustified. No conclusion about masks at arbitrary intermediate reductions inside a decoder is needed.
* An attempt to obtain a varying history through p used a stage counter and a parameter erasing the counter at I. A counter read to distinct normal numerals on Ω cannot be erased at I by the same states. The head computations obtaining normal forms replay at I. Keeping an independent counter no longer explains why the instance at I should be periodic. This does not exclude other histories. No upper bound for the full fixed set follows.

## Reproduction

Run with the pinned toolchain.

```sh
set -e -o pipefail
python3.12 experiments/closed-images/trace.py | diff - results/closed-images/check.json
cd formal
export LEAN_NUM_THREADS=1
python3.12 ../experiments/closed-images/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Script](../experiments/closed-images/trace.py) 385c2fb035178bae654ef54ace7d8ec04bbeaf4ec4622a30132e14dda37ca41f
* [Evaluator](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Output](../results/closed-images/check.json) 90097478b23caf171958eedfb9755bd6290c221b019a34758d23e0c0979033df

Python 3.12.4 PASS. The first array records the number of probes, single cuts blocked and disjoint double cuts blocked on each of five normal inputs. All 46 singles and 134 doubles block. The stub returns a pair with a passive second field. At 22 stops from the raw syntax through the start of the dispatcher for k = 0 to 3, a single cut blocks 7,926 times and leaves the identical packet 5,328 times. Without the check the four raw calls give 32 changed packets across their single cuts. The first test covered only 18 stops. The replay adds the last stop after the prefix and the double cuts in the supplied normal programs. The script uses weak-head steps and literal identities, raising on fuel exhaustion. It neither runs the self-referential enumeration nor proves the theorem for all terms.

Lean 4.33.1 stdin PASS. Does a finite cover on just the zeros, with avoidable exceptions, force a single search test to hold everywhere? ClosedImages.select uses [ZeroReturn.Search](../formal/FrontierResearch/ZeroReturn/Search.lean) and reports propext, Classical.choice and Quot.sound. This checks the selection implication given the search, invariance, exception and coverage premises. The actual construction of predicates, comparison of forests and proofs of the count statements remain ordinary mathematics. No new Lean file or full formal build.
