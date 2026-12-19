# Review of products along paths

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7858188400) · [Proof](../notes/product-paths.md) · [Replay](../experiments/product-paths/replay.py)

Base 926832e2f3197a99a6aa1cc50d06152b09d90155. The proof is ordinary mathematics. Two independent adversarial readings passed §§1–4. One requested that the hypothesis on the open product be explicit at the start and that symmetry and the subgroup hypothesis be repeated in the path arguments. These clarifications are included.

## Proof checks

* [Closed associativity §3](../notes/closed-associativity.md#3-three-arguments-at-a-join) only uses the associative law at closed terms. The strengthening uses disjoint whole copies within each history. Even when there are repeated shared middle marks in two copies, the graph has one edge between those two vertices. A star cannot have two vertices of opposite sides without an edge between them. No finiteness hypothesis on the set of all possible splittings enters.
* The coloured agreements give an upper bound on which slots are shared. They require no common origin of occurrences just because they display the same closed term. Keeping the two unshared lists in E even for the first colour of a and the second colour of c is important. A single provision of a pin for each letter suffices. The pins do not vary within a comparison.
* In §2 the letter lists in (2) have common shared tuple (y,x,y,x). The first use of commutation is at the two products within each side. For a subgroup use only f and d, which commute. The inverse-free test has shared tuple (e,a,b,e). Retraction handles all intermediate arguments outside the monoid. Transposing and exchanging A,B sends the missing arrows t→A and B→t to one another. For a missing A→t the preliminary swap is essential.
* Persistent groups refer to labelled paths of reductions from the witnesses. The separate universal subterm argument can use a different wait for each requested closed class and each starting reduct. Neither conclusion gives a common observer that extracts the displayed terms. The subgroup might be trivial, and we have no symmetric separation theorem for all pairs.
* In §4 reverse order on the second entry ensures both greatest elements of grades and stabilization of increasing sequences. Decreasing sequences need not stabilize. Supplied pin triples are parameters of separate operations. The grade map of the extension is verified first at both prescriptions, then by monotonicity everywhere. A monotone extension without the grade constraint would not suffice. Least solutions use finite dependence at each coordinate and do not require a single stabilization stage across infinitely many coordinates.
* The algebra is an obstruction to using these identities, path relations and recursive choices alone. A two-idempotent monoid in the original problem would have to act on a closed retract in pure β. The construction does not have that status. In particular its divisibility is total because a larger grade multiplies a lesser one to the latter, and at a common interior grade one can add the difference in counts. The additional equations available by actually splitting a β-reduct remain a possible way forward.

## Reproduction

Run from the repository root without Python optimization.

```sh
python3.12 -B experiments/product-paths/replay.py
```

Python 3.12.4 and 3.13.13 gave identical results. No random input. SHA-256 of the script is `b26485d4ddc18a6e3c9baf0d8327244cc52b58f82dde78bbf3f7905315e67442`.

```text
tree overlays 2269
prescribed inputs 781250
brute extensions 49152, directed edges 344064
directed and symmetric distances 1..11
```

The overlay test tries all pairs of antichains in a binary tree of depth two, and each subset of possible shared edges between them. It propagates forced colours independently of the degree check. The five-element sample includes distinct elements of one grade. For the separate three cubes of 14 bits, compare the extension to a scan through all prescribed upper inputs. Coordinate maxima of allowed values stay in each two-element set, so it contains the least prescribed upper inputs whenever present. The edge test uses all four truncations N=1 through 4. An initial run with a dictionary for the cubes was interrupted because the negative counts produced colliding hashes. Direct indexing by the bits fixed that performance issue. These are finite checks of the formulas.

From formal with the pinned Lean 4.33.1, LEAN_NUM_THREADS=1, run

```sh
python3.12 -B ../experiments/product-paths/replay.py --stdin | lake env lean --stdin
```

ProductPaths.left and ProductPaths.right check the two threshold identities for (4) for all eight input bits on each side by kernel computation. Both printed empty axiom sets. The graph, β, order, and fixed-point arguments are outside these Lean checks. No new Lean file or full build.
