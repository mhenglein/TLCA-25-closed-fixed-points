# Checking the visit and supply bounds

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7804301458) · [Argument](../notes/continuing-query.md) · base `a21ba97354919e5e8c836ae5873d2187ca7a3a59`

## Adversarial checks

* Projected states with equivalent arguments need not loop. Two independent counterexamples used a constant operator and reductions in the pending operand. See the train in §1. It even permits arbitrarily many apparent repetitions on a terminating trace. This counterexample makes no deep query.
* In the new gate, d and g have to be bound before using the projection. Writing the literal projection under d instead gives comparison steps which remove the gate before the high copy is made. The version with a second gate on a variable standing for the next level would need a separate boundary convention. Section 3 has one gate on the outer application, then one on each node of F.
* Independent readings checked the alignment of exterior visits, including bound lookups, and the origin of the match on the opposite trace. A low ordinary binder can specialize to the chosen projection. This is precisely the remaining case. A high ordinary binder still has an application at the root of its body in the common record by the inherited rank bound. No bound is needed on evaluation of a label. For multiple holes the copies of one comparison step can be made simultaneously.
* The two maps are separately increasing. No argument adds their image cardinalities. The record comparison uses the closed class of the actual colliding programs to terminate the unrolling. It gives no return with a free input in those positions. The level and arity consequences are independent of that class.
* The supply bound propagates agreement only **forward**. If a marked argument or a marked result is copied, an old pending redex could receive the new token on its whole application. It cannot receive it at the exact root of its binder. This is needed to use the entire ordered set of recipients. At a permanent push the saved argument is unchanged between the push and descent. Independent review checked that the projection agreement and token comparison continue there.
* The small-jump control was checked separately for ordinary visits and ordinary pops. Its chain of identities on the incoming operand is important. Merely passing that operand through unchanged would allow a large upward jump when the exterior consumer eventually demands it.

## Reproduce

From the repository root run

```sh
python3.12 experiments/continuing-query/trace.py | diff - results/continuing-query/check.json
```

**PASS.** A [closure evaluator](../experiments/continuing-query/trace.py) assigns levels to the literal syntax in a finite unrolling of §6 and compares it against actual recursive calls at labels I and Ω with tuple lengths 0, 1 and 3. At 32 successive displays the unrolling has 3,696 visits and 1,056 pops with 559 supply edges. The tests check jumps, height two, levels of matching pushes, agreement at corresponding pops, and ranks and arities at 3,663 gates in each recursive trace. [Output](../results/continuing-query/check.json). This tests the proposed simulation and a control failing the necessary condition. It neither assumes nor finds a collision. Infinite segments, arbitrary contexts and arbitrary comparison steps are treated in the ordinary argument.

From `formal/` in the pinned environment run

```sh
python3.12 ../experiments/continuing-query/trace.py --stdin | lake env lean --stdin
```

**PASS.** The questions were whether the partial bijection yields both strict orders and whether agreement propagates along chains with no length factor. Gates.both checks the order implication. Gates.align uses strong induction for a recipient set represented on naturals, allowing an infinite list. Gates.bound checks the single bound along the resulting chains. The first uses propext, Classical.choice and Quot.sound. The last uses no axioms. An initial contradiction step applied the strict inequality to irreflexivity in the wrong order. The embedded test assumes the order, preservation and low-level hypotheses established by the ordinary projection argument. No full formal build.

## Resume

Read [§2](../notes/continuing-query.md#2-the-two-lists-of-calls) together with [§5](../notes/continuing-query.md#5-alignment-through-a-chain). The projected calls must have the right pending arguments at every cut. Can a visit and one of its required images ever lie on the same supply chain? To use any exclusion globally one must also treat operators whose unrolling never visits deep syntax and fixed classes indistinguishable by the permitted descents. The original count is open.
