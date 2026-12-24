# Which equations from backward histories imply infinitely many fixed points?

22 December 2026. [Backward histories and Lean input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7935253704) · [Projection rule and strictness](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7935506941) · [A108 notation](a108.md) · [Limitation and example](omega.md)

## Result

Suppose a single closed F has two closed inputs X and Y, each admitting a backward history. They can come from different histories. A history at X is a sequence of closed terms with

    h₀ =β X,                  F hₙ₊₁ =β hₙ    for every n.

Every fixed point and every point of positive period has such a sequence. It need not repeat or be computable. No argument here passes from a separate predecessor at every depth to a coherent sequence.

Begin with X ≈ Y. Close under β, reversal, transitivity and all closing contexts, including below binders and with multiple uses of the hole. Add the following two rules. If Z and W are closed terms **neither of which reduces to a lambda**, then

    Z A ≈ W B    implies    Z ≈ W    and    A ≈ B.

At any point, new equations can be used in other contexts or projected again. The resulting relation is a device for testing the hypothesis. Solutions are still counted only up to finite λβ.

If this system equates two terms with different finite views, or equates an [A108](a108.md) escape q(t) with a Good value for the same menu satisfying `Premises`, F has infinitely many closed fixed classes. More precisely some tail of i ↦ `Probes.sol F i` is injective modulo β. Every term in this tail really is fixed by F. For the A108 target there is also a stronger direct case. If one closed H sends X and Y to the two targets up to β, the **whole** probe sequence is injective.

More generally start with a finite list of triples (F,X,Y) with the history hypothesis for each triple. Equate X and Y for each, then use the same rules. Either forbidden conclusion implies an injective tail for **at least one operator on the list**. To get a result for a particular operator, one must account for the other alternatives. This argument gives no 2n−2 bound like the one in [the fixed-point test](a108.md) for derivations without projection.

## Argument

In this section write Sᵢ for the ith unpadded probe of the relevant operator. A collision means Sᵢ =β Sⱼ with i ≠ j.

1. **Finite observations.** If there is a collision, for any closed X with a preimage at every depth that itself has preimages at all depths, any view read at H X is read at H (Fⁿ y) for some n and all closed y. The observer H may have free variables. Indeed [Probes.axes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b93cc680c04d4a13bb734b0ee6239fb62a97c00c/formal/FrontierResearch/Probes.lean) gives a two-place term v with v(x,Sⱼ) =β v(Sᵢ,x) =β Fᵏ⁺¹ x. Supply a sufficiently deep preimage x and track the finite reading on both axes. Truncate the two probe computations beyond their finite uses. The two projections give the same reading with both continuations free. Specialize one continuation back to its fixed probe to obtain the asserted power. The receiving point needs just one level of unbounded depth because the reading is now uniform. The exact two projections and specialization are `DeepObs.bothFree`, `collisionView` and `transferDeep`. In particular any two points with histories agree after every open observer.
2. **Marked changes.** At selected occurrences of the seed for F and index i allow the replacement K(pack Y), for any Y admitting a history. Here K ignores one argument. Occurrences may use different choices, including after copying. If a β-reduction runs on the original term, the marked change can be made on its reduct with result β-equal to the first changed term. The essential case is the unfolding of a seed. Use Y′ from the history with F Y′ =β Y at the new site. No periodicity is required. The proof of `DeepMoves.advance` uses parallel steps and checks substitutions under binders.
3. **Common endpoint for a pair.** In the two axes of part 1 take preimages L and R of X and Y at depth k+1, still with histories. The term v(L,Sⱼ) represents X and v(Sᵢ,R) represents Y. At the seed in each displayed S replace using a predecessor of R and L respectively. The two results are both β-equal to v(L,R). This is `PastFork.fork`.
4. **Composition.** Suppose each participating operator has a collision on every tail. Relate A and B if, for every lower bound l, they have paths to a common endpoint using only indices in some finite interval [l,h). Paths use β and marked changes of operators having at least one collision. For the two successive relations A to B and B to C choose disjoint intervals, the second starting at the first one's h. At the fork out of B, move the first changes to a common ordinary reduct by part 2. Different indices give distinct seeds, and each seed has normal halves. They can neither coincide nor nest. So the two changes commute there. An induction on the paths fills the rectangle, giving transitivity. This never requires incompatible replacements at the same seed to commute. The relation is closed under contexts. By part 3 it contains all the supplied equations.
5. **Projection.** A reduct of Z A keeps the application boundary since Z has no abstraction reduct. A marked change at that boundary would have a lambda on the left, so every change splits. After the change the new left component still has no abstraction reduct. This uses the observation lemma for that operator and the single view λ.□. Without the collision condition a replacement need not have this property. Transport along the entire path, then split the β-comparison at the joint endpoint by confluence. Both projected pairs have common endpoints using the same index interval. Thus the relation in part 4 also respects the two extra rules.
6. **Exclusion.** By part 1 the changes are among the rules justified by agreement of observations in [the earlier A108 argument](a108.md). The paths to their joint endpoint can be simulated by those rules and forward reduction. At each change apply confluence and part 2 to handle any intervening β-conversions. This gives agreement of views at the endpoints and excludes the escape versus Good meeting by the earlier strict descent. Hence one of the operators must have a tail without collisions. In the direct case, just one collision suffices for part 3. Apply H before simulating both paths, with no composition or repeated collision required.

## Audit

The history and projection results each passed independent review and external Lean 4.33.1 on [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c). The links at the top include the exact input and commands. The assembled inputs were regenerated from the issue attachments and rerun. The 36 reports for the history test and 43 for the projection extension each use only a subset of propext, Classical.choice and Quot.sound.

| Last declaration group | SHA-256 of assembled input |
| --- | --- |
| `PastFork.orbitTheorem`, `direct` | `46c73aef5b2e22b11d432fc0c0ecdb8a681b766249dd4181791b5f324b1d3b21` |
| `PastFork.historyCancellation`, `viewsConflict` | `260f0d84c5857495fcdfb18d3fe8d1a1bf0120940da8d54610957ae4abe6d8b3` |

The remaining implication for Q001 is unproved. An arbitrary finite non-singleton family would supply equations. We need to derive a forbidden pair from them or find a stronger exclusion. In particular a mixed entry having a complete history gives an equation with every fixed point. That does not make the mixed entry a new fixed class.
