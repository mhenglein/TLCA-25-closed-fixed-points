# Review of changing a parameter in a fixedness proof

17 December 2026 · [Proof and limitations](../notes/parameter-proof.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7823476941) · codex/tlca-25-20261214 from ed9a94f52ee009943c38685668433cf74c8862b1. Exact revision and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Proof review

* The first attempt to transport a witness began with x itself and used transitivity at unchanged lengths. This is unjustified. Inserting H c₀ x gives the strengthened induction (1). Independent review checked the orientation, closure on divergent inputs and compatibility with idle rounds. The same review supplied the test of the true minimum sum. The choice of the final operand uses off-key uniqueness only in that test. It avoids a finite set of β-classes, with no claim of effective selection.
* For truncation, the proof representation matters. Use literal parallel steps and ordinary syntax trees. A depth-one field giving the total number of contracted redexes, a subterm hash, or a list of addresses would be an additional observation. Each newly added layer has the same unchanged data on both proofs and each path. A script-number cutoff is outside this test.
* Independent checks of (2) required a common open reduct **before** filling the changed input, a fresh empty tail for the selected back and separate permanent tags on failures. Without those tags two failed waits could coincide and connect both colours. The Ω prefix is a zero for exterior replay. A normal payload sits under the free wrapper head in the lifted body. The kernel proof handles the extra failed classes. The common-target argument uses only finite reducts.
* A separate check obtained the descendant obstruction also by exposing a stream of waits in an equality tester. The ancestor argument in the note uses that checker's race on literal syntax and does not require a key. For the latter one can let the simulated program return a Boolean choosing between two untouched arguments K′ and B. This guarantees a directed path to the promised syntax.
* Final independent read of the note found no error in the minimum-sum proof, the two directions of the size obstruction or the orbit test. No argument supplies P ≠ b(K). The nonfixed trajectories never enter the promised domain of a classifier for fixed inputs. The conditional size obstruction is inapplicable as a proof of its own separation hypothesis.

## Replay

```sh
python3.12 experiments/parameter-proof/trace.py | diff - results/parameter-proof/check.json
cd formal
python3.12 ../experiments/parameter-proof/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/parameter-proof/trace.py) 2911897407fa33dff8f63d3fb3f5114acf43b469bf0726082e71aaf2d268cbcf
* [Interning and substitution](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Output](../results/parameter-proof/check.json) 65c2630833724eb85aa17e78a6ae8cde65f75ea5af8c8d9153ae34c2b3e5d3ee

Python 3.12.4 PASS. The script verifies each step of nine (2,1) joins by independent enumeration of all parallel reducts. The walk uses two different expansions of a Boolean and two returns. A second test uses literal A123 heads at twelve levels. A finite preselected winner replaces unbounded waiting, with Ω on failure. Each of twelve paths with one back reaches exactly the syntax obtained by fronts alone on the changed input. The losing tag persists. The first test of the flip used inconsistent bound names and then a substitution rejected by the capture check. Using Boolean selection between closed tags gives the literal target without renaming. No random choices. These runs test the paths and failure guards, without simulating the undecidability arguments.

Lean 4.33.1 stdin PASS with one thread. Does transport preserve the class as well as **both** arm lengths along an arbitrary β-conversion? Stagger.transport uses [Rounds](../formal/FrontierResearch/Directed/Budget.lean) and the repository's pure β-conversion. It gives an existential spelling at the second parameter for the literal binary application H c x. One may specialize to the empty variable type. Only propext and Quot.sound were reported. The approval, minimum, cone and size results are ordinary proofs. No global audit or formal build.
