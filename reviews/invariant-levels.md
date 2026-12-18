# Review of the invariant levels

18 December 2026 · [Argument](../notes/invariant-levels.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7855650100) · Based on `333dfe6b808e546da01e25eb1aae026b31d91b1c`

**Status.** Ordinary proofs of relative totalization, exact levels with arbitrary computable permutations and the table obstruction. The full count in the control is ℵ₀ by the injection M. The finite counts in the note refer to restricted sets only. TLCA 25 is open.

## Adversarial review

* One independent reader checked the effective construction and tables. At a possible first violation there are only finitely many assigned indices. References to the new texts inside a closed H do not invalidate a certificate of its two endpoint equations. In the diagonal request the verification uses membership in an old column. A new certificate would be circular. In the last paragraph we made explicit that the action on the numbered subset has to be computable.
* A second independent reader checked the β arguments, the inverse permutation in the half and the cofinal stream. An earlier simplification with unguarded payloads fails by the M(p) example. The normal tag in a rigid position in the open half survives all simultaneous replacements away from a spine prefix. The proof does not require the edited halves to coincide. Histories giving the whole generating set range over all starting columns.
* Rechecked the dependencies on [Represented actions §§1–2](../notes/represented-actions.md), [Hidden orbits §1](../notes/hidden-orbits.md), [Finite powers §1](../notes/finite-powers.md) and [Shortening paths §§1,5](../notes/selector-comparisons.md). The input numbering has c.e. equality, preimages of the permutation can be found by search and the representation requires no projection onto that numbering. The arbitrary open state bodies in the comparison of calls permit the inserted projection and update. At every merge of two references into the old space, a new link between old vertices is unnecessary and could invalidate the argument. The graph leaves both links alone. Finite solvability then justifies the equation using old equality. Every unexpected equality violating a prescribed inequation would have a finite path. The tests do not require deciding equality on old names.

## Checks

The question for Lean was whether the one-sided label rule (3) suffices to bound the path length and place **each** intermediate point of an arbitrary shortest path in the specified subset, including when same-label steps move outside it. Replay with the pinned toolchain from the checkout.

```sh
python3.12 -B experiments/invariant-levels/replay.py
export LEAN_NUM_THREADS=1
cd formal
python3.12 -B ../experiments/invariant-levels/replay.py --stdin | lake env lean --stdin
```

* Python 3.12.4 passed 40 transitions including mixed halves at five different tags, plus four M unfoldings, using both [the de Bruijn and named substitution checkers](../experiments/fixed-descent/control.py). The finite graph check tested 91,125 ordered triples of equations at two variables and three old names. Independent assignments on four orbits with offsets −4 through 4 gave witnesses for 9,207 triples. For these, the forest solution satisfied all three equations and all 333,490 individually witnessed inequations. For triples without an assignment in those intervals this test makes no claim.
* Lean 4.33.1 passed. `Shortest.geodesic` depends on `propext`, `Classical.choice` and `Quot.sound`. The proof takes the step rule, disjointness and containment as explicit inputs. It does not check the marking proof, effective construction, representation or the unrestricted count. No new Lean module or axiom is used.

**Next question.** Can the need for unbounded parameters be overcome with information from an exhaustive finite fixed list, particularly with programs fixing both endpoints that act differently from all fixed shifts?
