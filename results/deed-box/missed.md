# Finite missed lists · 13 December 2026

[Issue 98](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/98). Route: enumerate the actual padded hits and a proposed finite list of misses as disjoint predicates. Apply the history diagonal to all closed maps sending a hit and a miss to those opposite sides. Test whether any such map can still return a fixed point on the resulting history. Separate escaping an arbitrary list from eventual entry into the fixed set.

**Result.** Under finiteness the actual padded sequence occupies exactly one class A. Every other fixed class is missed. Choose any such B. There is one complete backward history

    x₀ =β F x₁,  x₁ =β F x₂,  …

such that **every** closed H with H A =β A and H B fixed outside A has this property: no forward iterate of H x₀ is fixed. In particular this holds for H = I. The statement is about a common x₀ chosen before H. It does not claim the same for H xᵢ at every backward position.

Conversely, without any finiteness assumption, take one padded hit A and one missed fixed point B. Suppose for each complete backward history some closed H fixes A and B modulo β and some forward iterate of H x₀ is F-fixed. Then there are **infinitely many pairwise inequivalent missed fixed points**. Neither H nor the number of iterations need be chosen uniformly. This strengthens the conclusion of the [C015](../../research/claims/C015.md) test for this pair, and allows an operator before testing the history. No such operator is supplied in general.

### Why the finite list matters

Write P for equivalence to some original [candidate](../../formal/FrontierResearch/FiniteIterates.lean#L165), and Q for equivalence to an entry of any given finite list of missed fixed points containing B. The predicates are disjoint and closed under β. Both are enumerable. For P, the [syntax computation](../../formal/FrontierResearch/DeedBox/Missed.lean#L66) fixes the compiled padded program and constructs the varying normal tag and both copies of the half. It does not first discard the padding. For Q a finite union of conversion searches suffices. We need no test that a proposed list is correct.

Search on the literal syntax of x₀ for a closed H with P(H A) and Q(H B). Run two searches, one also requiring Q(H x₀), the other P(H x₀). The operator and three independent finite witnesses are part of each certificate. The [operator enumeration](../../formal/FrontierResearch/Interpret.lean#L69) covers closed terms modulo β, enough by invariance. If the first search succeeds, switch the history to A. This would give x₀ =β A, contradicting disjointness. For the second switch to B. [Histories.avoid](../../formal/FrontierResearch/Histories.lean#L102) constructs the literal self-referential tests and proves neither can succeed. The entire history therefore continues. This is [diagonal](../../formal/FrontierResearch/DeedBox/Missed.lean#L132).

Thus H x₀ avoids both predicates for every qualifying H. So does Fⁿ(H x₀): apply the same result to the closed composition Fⁿ after H, since both anchor outputs are fixed. If that iterate is fixed, it is an additional class outside both the sequence and the list. Otherwise the history has escaped the listed classes **without proving fixedness**. This is the exact fork in [challenge](../../formal/FrontierResearch/DeedBox/Missed.lean#L188). When Q exhausts the misses, the second case is forced for every qualifying H. When a suitable H exists on each history, enlarge the list with the new missed point and repeat, starting with [B]. [infinitelyMissed](../../formal/FrontierResearch/DeedBox/Missed.lean#L427) uses classical choice. It is not a selection algorithm.

A separate sufficient test needs only one closed family returning F-fixed points on **all** closed inputs and attaining both A and B somewhere. Run the diagonal for the identity dynamics at the two inputs. The family itself then sends the new start to an unlisted missed point. Repeat to obtain [infinitely many misses](../../formal/FrontierResearch/DeedBox/Missed.lean#L436). This argument does not assume its two inputs are A and B.

### The finite case and controls

The repository uses absence of a pairwise inequivalent sequence for finiteness. [finiteCover](../../formal/FrontierResearch/DeedBox/Missed.lean) derives a finite cover by successively choosing a point outside every prior list if no cover exists. Classical filtering gives a list of exactly the remaining classes after excluding a specified β-closed predicate. No decision algorithm is inferred.

A closed family into a finite fixed set is constant on all closed inputs. Otherwise divide the set into the class of the first output and the finite list of remaining classes. The identity-dynamics diagonal at the two inputs would force an output in neither part. In the original compiled loop replace every copy of the tag by the same arbitrary closed argument. The half still unfolds and discards one argument, so each decoded loop is fixed. [familyFixed and exactTag](../../formal/FrontierResearch/DeedBox/Missed.lean#L321) verify both facts. Thus all padded hits coincide. The finite count above one guarantees a miss, and the list for Q may now include every fixed class except A. This gives [finiteObstruction](../../formal/FrontierResearch/DeedBox/Missed.lean#L348).

For F = I the term I itself is missed. If a candidate were convertible to I, the seed-free normal target would permit cutting its tracked recursion with any fixed point, including λx.x x, making that point equal to I. [identityMiss and identityControl](../../formal/FrontierResearch/DeedBox/Missed.lean#L370) check the contradiction and successful escape for every valid list containing I. The identity map works on every history in this control. For a constant F the only class is hit, so the required B does not exist.

**Remaining question.** Can the revealed history be sent to an eventually fixed point by a closed H preserving A and B? For instance the collision equations give a binary term v with v(t,A) =β Fᵈ t =β v(A,t). Freezing either argument at A gives only an iterate on x₀. It preserves both anchors but fails to reach a fixed point whenever x₀ does not. The mixed value v(x₀,x₀) need not preserve B. No inference from the two axes to a successful H is justified. Neither the existence nor impossibility of a finite count above one has been proved.

### Verification

[Missed.lean](../../formal/FrontierResearch/DeedBox/Missed.lean) proves the mathematical statements through the identity control and both infinite-miss criteria from the repository definitions. The closing discussion of the axes is ordinary reasoning. No conditional construction of a self-describing classifier is used. Base fbcbfb1. From formal/ with Lean 4.33.1 run

```sh
lake build FrontierResearch.DeedBox.Missed
lake env leanchecker FrontierResearch.DeedBox.Missed
{
  echo 'import FrontierResearch.DeedBox.Missed'
  awk '/^(def|theorem) /{print "#print axioms FrontierResearch.DeedBox.Missed."$2}' FrontierResearch/DeedBox/Missed.lean
} | lake env lean --stdin
```

The scoped audit covers 51 declarations. 22 use no axioms, two use only Quot.sound, 17 use propext and Quot.sound, and ten also use Classical.choice.
