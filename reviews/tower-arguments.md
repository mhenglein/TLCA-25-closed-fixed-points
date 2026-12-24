# Review of a sharp bound in terms of supply rank

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827859506) · [Initial active test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828203579) · [Proof](../notes/tower-arguments.md) · branch `codex/tlca25-captured-arguments-20261217` in the revision containing this review after [2c20ff4c](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2c20ff4caf5a08a68920b98e3d5be0547a7bf3f1/notes/primitive-arguments.md), main base b93cc680.

## Scope

The main new calculation produces one exponential per round in two settings. First we count actual direct deliveries at a specified pop in a single run. This sharpens the height in [the old upper and lower comparison](../notes/captured-arguments.md#7-how-much-width-is-possible-in-one-closed-calculation) to additive error. Second we count persistent positions in arbitrary continuations at a given parallel cost. The second conclusion transfers to hypothetical finite examples above one. The first alone allows the constant operator and measures no level drop. No unconditional injection or solution of [Q001](../research/questions/Q001.md).

## Falsification

* **Counting newly created applications twice.** For a naive composition (D f) x, contracting D f produces the abstraction to receive x only in the next round. Here the function u(f) is written with its outer lambda already present. For the two ticks use two trailing d operands and grant exactly one per round. The readout at the test g needs two further rounds to produce the full iteration on the leaf. The active version needs one round more than a passive fork because the inner k applications are then new.
* **Grafting into old work.** An independent review asked whether an unconsumed frame of the iterator could still be below a q call. That would change its direct result edge. In the spelling after (3) all older tests have the selected subtree in a closed continuation and reduce to I without needing the continuation. Run on a fresh argument to see precisely how the empty stack is restored. In the selected chain check the frame after every use of a pair field. The selective projection correspondence preserves each pending frame at the q visit in both directions. A missing frame below this retained pop would require deleting a nonadjacent peak.
* **Several lost ancestors in one parallel step.** An earlier shorthand referred just to a cost in rounds, whereas the one-step result counts individual redexes. The review flagged this distinction too. In the inside-out schedule each later marked root still has its original binder immediately below it. Mark the static roots so that the dynamic correspondence remembers this. Every deleted pop has rank zero already before the schedule. This proves the one-per-path cost. An arbitrary composition of two inside-out schedules need not have this property. No backward alignment is used.
* **Loss of the shared allocation.** Contracting the outer e application would destroy it even while preserving a closed β-equation. Equations (2) and (3) explicitly leave it alone, also inside every older test. The last four steps take place under that binder. Copies of the literal e function position still use one allocation. The Python check inspects that allocation, not just a λ-spelling or binder name.
* **No separation for direct insertion at a single consumer.** Pair arguments work only for result. In the both-edge variant the diversity requires opening an allocation. For a single recipient, closed insertion values are necessarily equal. The divergent ignored arguments in the result variant have no lookups.
* **A persistent occurrence is not a call from the enclosing run.** Actual terms printed under Ω are deliberately inaccessible there. The inner program has the proved rates as a subterm under reduction. It need never run in the external head computation. Moreover, equal fixed values really can have arbitrary different marked arguments. They need no cancellation rule for their tags. In the second application of §3 it is the Ω wrapper that cancels and the argument inside the solution that stays live.
* **Offsets.** With h(0)=1 the first binary tree on the branch read at start 1 has depth 65,536 and 2^65536 leaves. It was not enumerated. The active direct run starts at 0, with depth 16 and 65,536 leaves. Its first rank 6 lies below the general estimate. Its continuation has the same argument with one lower level in the tower.

## Replay

From the repository root, Python 3.12.5 and Lean 4.33.1.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/forest_check.py | diff -u results/captured-arguments/forest.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.JoinCost.Expose
python3.12 -B ../experiments/captured-arguments/forest_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[Lean stdin](../experiments/captured-arguments/forest_lean.py) · 22 dependency reports, at most propext and Quot.sound.

* `Growth.lift` and `speed` prove the one-step iterations by parallel β on the actual syntax. `twoTicks`, `finishRead`, `leaves`, `output`, `advance` give the complete passive calculation for arbitrary open leaf. `consume`, `countLeaves` give the coarser n+5 and h(n+1) bound. The h(n+4) version in the note uses the exact index from `advance`. `allWords` and `sustained` prove persistence through arbitrary β reduction. `letters` proves β separation of the bit strings by the rigid normal forms.
* `Active.first` and `second` check the two distinct rounds under binders after formation of H. `readout`, `work` and `singleProgram` prove the entire syntax transition up to (3), retaining earlier tests and the chosen wrapper. `allDifferent` proves exact length and no repeats, `chainCalls` identifies the list after inserting E. `runCalls`, `printedRun` and `continued` check actual forward reductions of complete lists, the selected application and a prior wrapper.
* The machine simulation proof, quantitative rank inference, adaptation to the one-name version, subsequent use of the injection test, and the comparisons of fixed classes remain ordinary arguments. No extra type theory assumption or model of λβ is used in them.

[Direct controls](../experiments/captured-arguments/forest_check.py) · [trace](../results/captured-arguments/forest.json). On syntax with bound indices check the fully developed speed rule through j=4. Check the selective two ticks at j=0,1,2, direct trees of depths 2,4,16 and the depth-4 case with an extra binder, including equality to the literal inserted terms. Check 1,023 addresses of lengths zero through nine. The separate machine run starts on the raw named term at 0, **without developing it first**. It checks sharing, all ranks in the listed internal cones, direct edge recipients including the same bottom frame, order of all words in both captures, and the erased binding. The initial limit is six million visits. It finishes at 2,536,126 visits and 717,049 pops, with maximum height 7. No inference is made from a timeout or from sampling large trees.

SHA-256 hashes follow.

```text
3293c9edb98870164798b0e89b2ae7dbc97a4bc2b7cbadc54b5066dcfc662de3  forest_check.py
95c2859f49ceace8cff38a340338362fba97e7bdac38d1305a73048ea19b14fc  forest_lean.py
60d257481e86d48798d8afce214f9cf127197feb150eaefa47be6601fa9b18ed  forest.json
```
