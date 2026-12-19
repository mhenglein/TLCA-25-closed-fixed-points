# Review of associativity on closed inputs

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7857389563) · [Proof](../notes/closed-associativity.md) · [Replay](../experiments/closed-associativity/replay.py) · Base d86a04cc83effe1315e2babf1df6314efc73c6c6

**Status.** Ordinary proofs of a conditional uniqueness theorem and a necessary antichain condition. Two independent adversarial reads of §§1–6 found no substantive gap. The last commutative specialization and finite control are checked separately below. The existence of a monoid retract with two idempotents and the unrestricted count both remain open.

## Proof checks

* In §1 the two *middle* lists are filled by variables and closed zeros only. No prior open variable of the intermediate expression comes from inside a comparison program, since each is closed. A surviving free occurrence therefore records both incidence indices. Only the displayed waits need be marked, even if the program internally prints an entire list of waits. A coincident pin could bypass an unmatched slot. The proof separates the waiting sets, except inside §6 where every shared pin preserves its index and the allowed direction.
* In §2 all finite-choice searches ask for positive witnesses with finitely many tests. The existence of one assignment at all pins is used **before** testing at the four specific auxiliary arguments. No search tests a universal equation. The maximum-width argument applies to one particular written W, independently of how many copies p makes. Joining after simultaneous erasure is important because inserting an arbitrary closed term in an optional position might expose a binder.
* In §3 each residual of a whole product is a closed zero. When two opposite products overlap either can properly contain the other. It is the three **leaf** labels that must stay distinct, and each side's exterior label must stay outside its own whole copies. The sign belongs to a physical copy at the join. Restoring separate whole products at the end of the projected outer path permits signs that were impossible to assign before duplication.
* In §4 different L,R can witness the three triples. The fixed functions through G prevent any path from changing sign at those two interfaces. There is no inference from equality at all closed x to equality at free x. Both reversals in the table are necessary for the directed proof. The repeated use of one triple of waits in place of the distinct comparison pins was discarded because one-sided marks could coincide in the following join.
* In §5 the possible neutral heads with k operands really give different rigid spine lengths for k positive, even if arguments of the spines themselves contain Ω. At k zero centrality at the unit on a nontrivial monoid excludes a projection. Hence every output of this monoid is a zero under the stated hypothesis that one is.
* In §6 each step of the preorder is c.e. by enumerating closed programs and β proofs. A chain can be transported by keeping pairs that occur in just one reading and concatenating identical indices on shared positions. It cannot reverse the allowed direction. Each choice-lemma exclusion uses an actual missed tuple. The intermediate comparisons in the proof give antichains of genuine β-classes since β-equal terms are mutually reachable. Fixed witnesses to failure give an algorithm for each antichain separately. Neither review found a uniform way to identify a successful family or all the failing tuples from p.
* The second choice-lemma application retains the restriction from the first. In particular the left and right values used in the middle row come from **one** witness at T₂. In the commutative case the second outer split is another first-input split, with the exterior letter now the last argument. The same open diagonal with the reordered p follows by projecting that actual outer path. Its terminal comparison has the reordered exterior term. No argument permutes the inputs of p at free variables.

## Reproduction

Run from the checkout root. Python 3.12.4 and 3.13.13 agree. The replay is deterministic and uses only the standard library.

```sh
python3.12 -B experiments/closed-associativity/replay.py
```

```text
244 nested shared-b tests with both exterior restrictions
7381 assignment pairs, both orientations and relaxed controls
independent refinements through eight splits can defeat alignment
```

The first control exhausts three different shared positions at depth three with the middle at the leftmost leaf and any two prefix blocks containing it. Dropping the exterior restrictions permits the forbidden configuration. The second control follows all allowed paths for two functions from a common list of at most four slots. It also permits either direction of change in the seven-step control, inserts the missing middle edge, allows a nonfunctional or inconsistent assignment, and demonstrates a bypass through a repeated pin. The last control varies the sign partitions independently. It compares a separated coordinate test to explicit search over pairs of cells through five splits. These are finite checks on the combinatorics. The reduction and self-reference arguments are ordinary proofs.

SHA-256

```text
28117642986eec2f0ab8e0e4ed9ff16412c22f4a2cd2017a6d6a0d2456aa1074  experiments/closed-associativity/replay.py
```

## Lean stdin

From formal, using the pinned Lean 4.33.1 and LEAN_NUM_THREADS=1, run

```sh
python3.12 -B ../experiments/closed-associativity/replay.py --stdin | lake env lean --stdin
```

All four printed axiom sets are empty. In namespace SplitComparison, through checks the matching through one function with optional values. blocked checks the missing path even with the allowed asymmetric changes on each side. extend and antichain assume a value next(L) chosen from the fiber of the waiting tuple for each finite list L, with implications for the two possible replies. Under the no-link premise they check the two intermediate inequalities, addition of each new incomparable point and pairwise incomparability at every pair of distinct stages in increasing order. These abstract statements leave the implementation of waits, c.e. searches, β-reduction and the link to (1) to the written proof. No new Lean file or full build.
