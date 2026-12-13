# Cofinal redex counts · 13 December 2026

[Issue 98](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/98). Route: measure the maximum number of disjoint β-redexes under all binders. Bound the number of distinct retained seed indices by this width. Use the original padded sequence to test whether finite range forces bounded width or its opposite. Check the quantifier order and the converse reduction to Q001.

**Result.** Under the assumed finite count, every varying observer has the opposite property at every fixed point. Given any bound, some reduct and **all** its further reducts have more than that many pairwise disjoint β-redexes. Thus the proposed existence implication for finite counts above one is equivalent to [Q001](../../research/questions/Q001.md). This is an obstruction, not a finite counterexample.

### Quantifiers

Use the [approved pure β syntax](../../research/problem.md). Finite means no sequence of pairwise inequivalent closed solutions, as in C008. This agrees classically with finiteness of the set of classes since terms are countable. H varies when for every n there are closed x,y with H(Fⁿ x) ≠β H(Fⁿ y). They may depend on n. Distinguishing two fixed points suffices by [variesOfPair](../../formal/FrontierResearch/DeedBox/Collision.lean). Fix any closed solution X and any W =β H X. No fixedness of H X is required.

Count all β-redex positions, including under λ. Width counts the largest disjoint set. At an application take the maximum of the root indicator and the sum of the child widths, since selecting the root excludes every descendant. Width is at most count. A cofinal bound k means every reduct D of W can reduce further to some V with count at most k. This is invariant under β by confluence. The same applies to width. Merely following one infinite path need not visit a particular cone of reducts.

### Quantitative obstruction

Let Tᵢ be the [original padded candidate](../../formal/FrontierResearch/FiniteIterates.lean#L165). Index i repeats if some j ≠ i gives Tᵢ =β Tⱼ. Count indices, not pairs or classes.

1. For any finite list of distinct repeated indices, [finiteBatch](../../formal/FrontierResearch/DeedBox/Collision.lean) gives a reduct D of W such that every reduct V of D contains all their literal seeds. This uses the single-index cut, which can replace an axis anchor by its β-equal mate before tracking.
2. Different indices give different seeds by tag injectivity. Each seed is a root redex with two normal children. Hence two different seeds cannot occur nested. The [cover lemma](../../formal/FrontierResearch/DeedBox/Redex.lean) constructs a list covering all occurring indices with length at most width by stopping at a seed, otherwise concatenating child lists.
3. Therefore a cofinal width bound k permits at most k repeated indices in total. For example a bound of one rules out even a single pair. A finite exception set gives a tail whose members differ from **every** other index, even earlier ones. This need not give a computable cutoff from k.
4. Such a tail would exhibit infinitely many fixed classes. Under finiteness the repeated indices are unbounded. Choose k+1 distinct ones and apply steps 1 and 2. This proves the claimed growth for every k. The cone may depend on W and k. The conclusion also holds without assuming finiteness whenever repeated indices are unbounded.

For finite counts above one the identity varies, so this applies to every representative of every solution. The reverse direction of the equivalence is vacuous: the dichotomy itself precludes the premise. In particular there is no proof here that the premise is consistent.

### Why minimizing over a finite list fails

For every closed M, (delay M) I represents M and has exactly one redex by [freezing](../../formal/FrontierResearch/DeedBox/Basic.lean). This already gives a common bound on chosen representatives without finiteness. It gives no reduction from a later term back to a cheap representative.

Test that gap at B = Δ Δ with Δ = λx.(x x)(x x). B is fixed by I and has one redex. Each contraction replaces one B leaf by B B. The children at a fork are applications, so a fork cannot contract at its root. Parallel reductions preserve this tree grammar and never decrease the leaf count. Trees of arbitrarily many leaves are reachable. Thus B admits no cofinal bound. This example tests the quantifier error only. I has infinitely many fixed classes.

**Next question.** A genuine finite counterexample must have only finitely many classes of the Tᵢ, whereas [A047](../../research/approaches/A047.md) already realizes total collision with infinitely many other solutions. Can one use finiteness of the classes *missed* by the sequence to obtain an additional solution outside a proposed exhaustive list? Redex minimization on representatives supplies no such step.

### Verification scope

[Redex.lean](../../formal/FrontierResearch/DeedBox/Redex.lean) proves the list budget, tail alternative, growth, equivalence for C014 variation, one-redex representation and tree control. It imports Basic and Collision from the released 5f16e3b tree. No assumption about a self-describing classifier is used. The representative invariance argument and identification of width with maximum disjoint cardinality above are ordinary proofs. Lean uses the stated recursive width directly.

From formal/ with Lean 4.33.1, run the following scoped checks. The prior check.sh covers the earlier release only.

```sh
lake build FrontierResearch.DeedBox.Redex
lake env leanchecker FrontierResearch.DeedBox.Redex
{
  echo 'import FrontierResearch.DeedBox.Redex'
  awk '/^(def|theorem|inductive) /{print "#print axioms FrontierResearch.DeedBox.Redex."$2}' FrontierResearch/DeedBox/Redex.lean
} | lake env lean --stdin
```
