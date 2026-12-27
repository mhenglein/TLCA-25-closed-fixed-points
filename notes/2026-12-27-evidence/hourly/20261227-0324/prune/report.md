# Protected-pocket size discount review, corrected

H27-0324, private review. Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, issue [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150). No repository files, branches, external messages, or publication files changed.

## Verdict

The exact statement in [central/branch.md](../central/branch.md) resolves my earlier objection. Its “closed zero” means a closed subterm with no reduct headed by a lambda at its root. Therefore `λx.P` is not an eligible pocket. Also, reducing `P` inside `P Q` does not contract a redex at the boundary of the `P` subtree. The reduct remains inside that closed-zero occurrence, so the pocket is retained. My earlier boundary counterexamples were outside the stated scope and are withdrawn.

Under the branch assumptions, the size discount is a valid conditional one-step residual lemma. The remaining obligation is application-specific: prove that the marked old-field roots are retained and remain one nested chain in every reduct being quantified over. The finite fanout and label-reset controls do not refute the protected version.

## One-step pullback

Let `E(T)` be the eligible closed-zero subtrees of `T`, where eligibility is `Z =β P` or `Z P =β P`. Let `b(T)` be the largest set of syntax positions for which all eligible zero subtrees containing a selected position are mutually nested. Positions outside every eligible zero may all be selected. Let `o(N)` count positions of a closed argument `N` outside every eligible zero subtree of `N`.

For a beta step that substitutes `N` at `k` body occurrences, pull each surviving selected constructor in the reduct back to its actual source constructor. Context and body constructors are inherited or deleted. The only possible multiplicity comes from the `k` copies of `N`.

If selected positions inside eligible pockets occur in two different copies, those pockets are disjoint in the reduct. They violate the mutual-nesting condition. Thus at most one copy can contribute positions inside its eligible nested pocket family. Every additional copy contributes at most `o(N)` positions, namely the positions outside all its eligible pockets. Consequently

```
b(T') ≤ b(T) + (k − 1)₊ · o(N).
```

This remains true if the whole contractum is newly eligible. Any old eligible pockets inside the copied arguments remain present and disjoint. A selected position in two such pockets is still inadmissible even when a new eligible ancestor contains both. Positions outside those old pockets are precisely the positions charged by `o(N)`.

The argument tracks every retained residual copy. It does not assume that there is exactly one copy. At most one copy can lie on the selected nested pocket chain, while the other copies are paid for by their exterior positions.

## Applying it to the branch

The branch's marked starts are whole field applications on one designated old chain. Their roots persist under the allowed continuation because the field operators are zeros and the surrounding marked wrappers carry the roots once. At the first disagreement, the roots are in the printed child and outside the old wrapper. Earlier roots are inside the deepest agreed child. With the stated residual-lineage premise, all retained marked roots form one nested chain.

For a reduct containing the chain, the fresh-letter argument identifies each selected charge with a host syntax position. The host either lies outside every eligible zero, or lies in one member of the nested pocket chain. The pullback lemma therefore supports

```
b(Y) ≥ t_j − 1 ≥ j,
b(Z) ≥ t_r − 1 ≥ i + r − d − 1.
```

The same reasoning applies after copying an eligible zero. A copied pocket is a separate closed-zero occurrence, and only the one occurrence on the chosen nested chain is needed for the `b` witness. The other retained copies do not invalidate the witness or create an uncharged interior contribution.

## Remaining condition

The measure lemma alone does not prove that arbitrary marked roots in an arbitrary reduct are on one chain. If a continuation were allowed to retain roots on two unrelated residual branches, those branches would be covered by disjoint eligible pockets and would not form an admissible selected set. The branch must therefore retain its explicit ordinary residual fact that the chosen field roots persist and stay on the designated nested chain, including after the open-list restoration and projection through partial fields.

That is the only substantive gap I found after reading the exact definition. The custom `vertical/literal_grid_list.py` control demonstrates simultaneous growth in a relaxed generator and does not refute this protected-chain lemma. The `reset/collision.py` control shows that fresh relabelling loses history, but `b` is semantic and does not rely on reset labels.

Status: **PASS conditional on the branch's marked-chain and protected-boundary residual facts**. Earlier objections based on `λx.P` and a boundary contraction of `P Q` are withdrawn. Assignment released.
