# Review of ordered links

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7798912517) · [Proof](../notes/ordered-links.md) · initial base `d105e2bdbee7523d1155f26421b3ade588bcdbef` · parent `e6c8004abb96e140acd25757a8c5202c184a034c` after an independent portability edit to a released path

## Adversarial checks

* The first differing front counts must compare **both** original tokens to the indicated print ends through later edges. Using positive counts 1 and 2 gives sufficiency without requiring equality at the first root. Independent review sharpened the finite menu of possible hits to a bound counting two orientations per **last** redundant split. Subsequent choices then use forced bridges. The proof makes no computability claim about the infinite tail graph.
* Review of unfinished reductions required the induction to include a free head prefix before the paid rounds. With one argument left, the old payload can be under a binder. Compare the bodies with a variable end and the actual tails separately. Pairing them is grafting into different positions. This keeps both budgets for every token. The separate statement about two colourings only needs a finished common forest. Both erasures are finished since the marks are closed zeros.
* The finite obstruction uses a target **spelling** fixed before taking the delay. The graph may have infinitely many incidences even when a class has no redundant split at all. A loop at 1 followed by edge 0–1 permits movement at 0, while the reverse order forbids it. Connectivity in the full graph cannot replace the ordered test.
* For the programmable construction the first proposal used Ω applied to the index as the second field of each source. This would lose uniqueness modulo equations on zeros. The [correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7799226249) uses normal numerals. Repeating a single filler loop can give its class unboundedly many redundant addresses. The final proof uses fresh tag 3 sources and checks their interaction with **all** raw prints. At an auxiliary link, the proof only replays when the packed premise holds in the given theory. Each finite release includes all of its own premise functions. Independent review checked both the halted schedule and the unbounded one.
* The periodic bijection works for every theory on success. The kernel calculation uses just the theories specified in §4. In the other direction the injection of cycles is in pure β. Candidate exceptional tuples are fixed independently of the delay. The minimum in the exclusion includes all tag spellings and phases. The final joint price drops by at least h−2, paying explicitly for the two changes of guarded list syntax. The proof separates positions at the **same letter** in different traversals, which suffices for exact period. There is no effective assertion about finding h on failure. A final independent read of the two halves found no material gap. The summary was qualified on packed premises and on the Π₂ promise.

## Checks

From the checkout root, Python 3.12.4 and Lean 4.33.1 with the pinned toolchain on PATH. No random inputs.

```sh
set -o pipefail
python3.12 experiments/ordered-links/trace.py | diff - results/ordered-links/check.json
export LEAN_NUM_THREADS=1
python3.12 experiments/ordered-links/trace.py --stdin | (cd formal && lake env lean --stdin)
```

The [experiment](../experiments/ordered-links/trace.py) constructs both ordered rows explicitly at each node for 0 through 3 children, with independent counts at every level, evaluating possible comparisons by finite recursion. It compares with a second calculation using only reachability after deleting successive edges. Inputs cover all oriented sequences including loops and repetitions of length 0 through 5 on two vertices, lengths 0 through 3 on three vertices, and one, two and three triangles. The [results](../results/ordered-links/check.json) cover 2,188 graphs and 5,205 starts. The 4,426 moving and 779 immobile starts agree on the entire set of opposing ends. Among moving starts 1,888 attain the numeric bound.

The 40 driver fixtures use a literal A123 syntax with simple variable-headed print programs, normal coordinates, 1 through 4 phases, delays 3 and 6 and a normal and a divergent tag. They test normality of N and the exact successor phase, including the guards, by named and indexed substitution. The samples use 460 head steps and 80 guard removals. They test syntax, without claiming that the sample menu implements the certificate enumeration or that its delayed terms are inequivalent.

**Lean stdin.** `Ordered.bound` injects the set of possible opposing ends in the split model into an index satisfying Both paired with a Boolean. The implicit relation C records connectivity from one fixed vertex. It decreases with index and always includes that vertex. Split records the four facts used when the token opposite it changes. `selectLast` discards through the last split of type Both and `suffix` proves the remaining output is unique. Lean reports no axioms for `suffix`, and only `propext`, `Classical.choice` and `Quot.sound` for `selectLast` and `bound`. No new axioms. The transfer to the model, attainability, reductions, counting and computability arguments are ordinary mathematics. Full formal build not run.

Driver SHA-256 is `cf57d32d9bc86e93a44f584fb77630f3544c8c523115ee3a2706f66b71341744`. Output SHA-256 is `67ce164315b1db4998e0d2e25dfd85b5a1b36cbe666455bf1773bfa44db9f9a6`.

**Resume.** Test whether a release controlled by candidate solutions, as opposed to an external number, can force a finite upper bound while preserving an inequivalent pair. In particular finite batches may already validate a merger at the protected inputs. Neither the common kernel nor a restriction on normal inputs can exclude that.
