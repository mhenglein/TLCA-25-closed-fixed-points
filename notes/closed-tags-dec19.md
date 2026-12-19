# Excluding a family of closed tags by the shape of its body

19 December 2026 · [Issue 172](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/172) · base `4d725ef` · [checker](../experiments/closed-tags-dec19/trees.py)

Draft ordinary argument and bounded checks. The result depends on the label invariant and Lemmas N and T of [Tags under need](tag-need.md). It does not decide the unrestricted fixed-point problem.

## The two examples

Both λx y.y (λz.z z) (x x) and λx y.y y (x (λz.z z)) use every binder. So does M = D D p where D = λd q.F (d d q). Contraction preserves this property and the free variables, since every substituted argument survives at least once. Thus no reduct contains a vacuous λz.e for closed e. In the notation of issue 172, E is empty in both examples, even though Ω can be an operator. This is already [C017](../research/claims/C017.md). The program NEED does not certify these two examples.

## A sufficient condition beyond that case

Let F be closed and have need, meaning w stays free in every reduct of every positive iterate Fⁿ w. Use the labels and flow sets of [§5](tag-need.md#5-the-flow-analysis) on M. Let H include every possible application label with Ω on the left, as computed by Lemma F. For each h in H take every abstraction label z in the flow of its right child, then every abstraction label b in the flow of the original body of z. Collect these b in B.

Consider tags Ω (λz.λx.T), where T is a binary application tree with all leaves x. In any occurrence in a reduct, the inner binder has a label b in B by the child invariant. For every b, apply one of the following tests to its original body.

1. A leading abstraction stays an abstraction while that copy of b survives. It cannot yield T.
2. If the head is the variable of b applied to j arguments, that head and its j applications survive while the binder stands. No substitution from outside the binder can replace the head. Record j.
3. Otherwise seek a tree U whose possible root labels relative to b form the empty set. For a leaf take all original occurrence labels bound by b. For an application L R take every original application label a for which the flow of its left child meets the set for L and the flow of its right child meets the set for R.

**Claim.** If step 3 succeeds wherever needed, F has countably infinitely many closed fixed classes.

**Binder ancestry.** Initially label each binder and each variable occurrence separately. Track each physical copy with its own fresh bound name and the original label. A contraction removes its binder and substitutes only for occurrences bound by that particular binder. In a copied argument, each occurrence bound inside the argument is copied with its binder. An occurrence bound outside keeps its enclosing binder, since substitution avoids capture. Other surviving occurrences keep their binders. Inductively, a variable bound by any surviving copy of b therefore has a label from the original occurrence list of b. In particular, an outer substitution cannot introduce a fresh reference to the inner x. This reasoning allows different copies with the same label.

**Proof.** For each actual subtree of T its root label belongs to the computed set, by induction. At a leaf this uses binding preservation under capture-avoiding substitution. Different copies of the same binder label may contribute to the same set, which only adds possibilities. At an application use the child invariant twice. Thus the missing tree for b cannot occur anywhere in T under that binder.

Let U₁,…,Uₛ be the missing trees, and let J be the maximum recorded arity or zero if none was recorded. For n ≥ 0 use the left-associated Tₙ = x U₁ … Uₛ followed by J+1+n arguments x. Every leaf refers to the same physical binder. The terms λx.Tₙ are closed, normal and distinct by arity. There are infinitely many distinct such trees. For each, every candidate b is excluded by one of the three tests. Hence no reduct of M contains the corresponding closed tag. Lemma N supplies persistence of p. By Lemma T, equality of two distinct tagged fixed points would require such a tag in a reduct of M. The points are closed and the syntax is countable. ∎

The algorithm stores only sets for which it has an explicit witness tree. It skips a new set containing an earlier set. There are finitely many label sets, and skipping cannot create a spurious witness. Failure to find an empty set means unknown. The result excludes an infinite family. It does not assert that E is empty in general. For instance λx y.x ((λd.d d) (λd.d d) (λz u.u u)) already contains a closed tag. Its inner head arity is one and the construction avoids that arity.

## Checks

Run `python3.12 -B experiments/closed-tags-dec19/trees.py` from the repository root. The script prints each successful operator, the greatest reserved head arity (at least zero) and the missing trees indexed by binder label. It imports the original flow and NEED tests. It does not independently validate them.

Across sizes 12 and 13 the flow test refuses 79 normal operators. NEED certifies 54 of them. The tree test supplies the missing condition for **31 of those 54**, including **25 with an unused binder**. The other 23 remain unknown to this test. These are alternate arguments for already studied cases. They do not raise the minimum size of a possible counterexample. Sizes through 11 had no flow refusals in the original run.

Controls check the two relevant examples, an explicit closed tag, a synthetic state with a self-loop and its broken-edge mutation, and an erasing operator that would pass without need. The checker constructs the first three tags for each positive case, checks arity, distinctness and containment, then searches up to 400 terms of at most 220 nodes per case. It finds none of those tags and detects an intentionally present tag in the control. This is a bounded check only. Python 3.9.6 and 3.12 produced identical output. No Lean proof.
