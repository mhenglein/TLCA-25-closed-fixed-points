# Review of the nested rows

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840633060) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840921033) · [Estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840983935) · [Step bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7841503338) · [Proof](../notes/shifted-arguments.md). Main base b93cc680, on `codex/tlca25-captured-arguments-20261217` after [366f1850](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/366f1850cd09c017386305e346a9be1dbb8fc0c0/notes/forwarded-arguments.md).

## Attempts to break the example

1. **Many disjoint contractions cost many single steps.** An independent objection correctly rules out calling the direct comparison on the raw syntax a bounded number of ordinary contractions. In §3 both new source terms have explicit applications of an abstraction with up to 18 parameters. On the short arm each closed argument is reduced at most once, before its many uses are created by substitution. On the other arm it is substituted as written. The bound is on those diagrams. The script applies one redex at a time, recomputes each result and requires syntactic equality at the end.
2. **Associativity cannot move two different centres past each other.** It cannot. The two sides of the literal boundary both give x before y. On the a side the remaining y is in the right comb, and on the b side the remaining x is in the left. The deletion at the far end of each comb is on a fixed, empty cell only. Lean tests the two one-step contractions and the induction on arbitrary descending lists.
3. **A β-equal operand need not have the same lookup history.** The argument uses actual in-body substitutions. The root of X I reduces to the next literal X in the stream calculation, with the alias lookups of the contracted bindings removed. It does not specialize the continuation R I to I. The test maps every retained binding, all its lookups, every pending frame and every retained outgoing edge. It also verifies the common endpoint by an independent run. Only corresponding visits in the two arms are paired, with no rule aligning arbitrary suppliers of a fixed recipient.
4. **The same slot can be reused.** Indeed this is the point of the control. We count concrete pushes and their pops. The carrier calculation follows the single occurrence leading to the central activation. Treating every earlier setup as requiring its own actual carrier is exactly the false strengthening under test. Prefix work inside all the other unmarked X's is allowed to be arbitrarily expensive. The shield P keeps the mark outside that work when a clipped row receives a marked argument. The two F transfers concern ordinary expansion of only the central call. Counting the extra setup frames of the guarded presentation there would answer a different question.
5. **Initial height and direction.** An earlier idea was to use one association on both flanks and a long plateau. This can double the height at each nesting. The opposite associations position the unique full copy nearest the centre on both sides. Repeated moves spend one leaf advance per extra truncation at most. The estimates use only the earlier shifts. No product of independent signs or uniform height of whole computations is required.
6. **Locality.** Sharing by a new abstraction for every row is genuinely weaker than one fixed localized comparison. Installing all of them independently on the central path does not preserve the literal join, since those abstractions also have to appear in the full flank copies. Treating the extra variables as closed terminals when truncating under their binders is invalid. A bounded initial program size is another missing restriction. We freeze this example at its stated scope. It invalidates using just these counting and projection properties to infer exponential carrier growth in the linear-height regime. It leaves the finite-count conjecture open.

## Checks

From the branch root, with Python 3.12 and Lean 4.33.1.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/shifted_check.py | diff -u results/captured-arguments/shifted.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch
python3.12 -B ../experiments/captured-arguments/shifted_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [Python check](../experiments/captured-arguments/shifted_check.py) imports the de Bruijn reducer and inverse address words from [directed checks](../experiments/captured-arguments/directed_check.py) and the guard from [forwarded checks](../experiments/captured-arguments/forwarded_check.py). For all 40 triples 0≤m,n≤3, 0≤i≤n it separately tracks the free target in each pushed closure and traces the final occurrence backwards through actual binding uses. These computations agree on every carrier's two endpoints. A third run restores the actual guarded central X, checks the two extra pending frames at setup i and follows its actual operator back through the expected 5i additional carriers. The forward computation uses linearity only in the marked prefix. The backward routine is also compared across projections on setup visits and a sample of other visits.

For (m,n)=(1,2),(2,2),(3,1) the comparison tests cover every row on both sides, both paths out of each expanded source, and every nonnegative vector in §4 at each i. They check respectively 9, 25 and 28 distinct positions across the chosen levels. For each move from one selected position they check every edge in its forward cone, and check that the original e pop belongs to every cone. At (3,1) the sum over the six expanded runs is 101156 visits. The maximum observed run of deletions is 50, the largest number of parameter binders is 18 and one arm uses 99 single steps. The separate direct calculation contracts up to 911 disjoint-copy steps in total on a raw arm, grouping disjoint sites only for speed. It verifies the same literal common term and the full projected address words, including each raw visit index. The bound of 99 refers to the expanded arm only. These are [finite controls](../results/captured-arguments/shifted.json). No bounded check decides the general problem.

The [Lean test](../experiments/captured-arguments/shifted_lean.py) defines a single-contraction cost, proves it implies reduction, and checks that factoring any one parameter costs one setup plus the cost on its argument. It checks both rotations, both empty ends and the common reduct at every height **assuming** both lists of profiles descend to the preceding entry and start at I. Six axiom reports use at most propext and Quot.sound. The grammar realizing the hypotheses, the simultaneous accounting at all 18 parameters, the machine projection, counts and their interpretation are informal.

SHA-256

```text
7755d15ec1610fece5ab5602535ffbb1d31fdb834c31b83836acf19956ea2524  shifted_check.py
73dd70933addd0860b564f743d567d0922556f27545a97e2491fe757bf1b4b9a  shifted_lean.py
24cef2a056398e6da3b8fd709294c30e1ee61d2209791528a030d343bc5da3ce  shifted.json
```
