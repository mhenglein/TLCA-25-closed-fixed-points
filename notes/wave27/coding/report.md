# Why a simple waiting test fails

27 December 2026 · W27 coding · [plan](plan.md) · [first attempt](first.md) · [finite powers](../../resolution/finite-bounds.md)

## Target and correction

Suppose a partial computable bound b must halt and be sound on every operator with finite fixed count. It may do anything elsewhere. We want an operator A which has a known finite count if b(A) waits forever, and **a finite count strictly above k** if b(A) returns k. This would refute such a bound. The first outline merely required a count above k in the second case. An infinite count would leave b free to return k, so would give no contradiction. Neither outcome is established in general.

## What the six tests show

Compare [the retained first run](../../../results/wave27/coding/gate_original.txt) with the [revised source](../../../experiments/wave27/coding/gate_switch.py) and [output](../../../results/wave27/coding/gate_switch.txt). In the first erased argument the original script supplied δ = λu.u u rather than Ω = δ δ. It was ignored. The last control originally duplicated the constant pattern in case 2. The revision supplies Ω and puts the final constant under another binder. The reported cone bounds are 400 and 2,000 nodes, with head fuel 40 and comparison depth 4. These are diagnostics.

* Cases 1 and 4 literally discard the gate. Each normalizes at the outer redex to an operator constant in x on both branches. The constant value may itself diverge. In general a reduction in a context with an inert placeholder that eliminates every placeholder replays by substitution. This principle requires the reduction on the open context. Mere eventual disappearance of an evaluated payload would be insufficient.
* Cases 2 and 6 are constant in x even though their two payloads differ. Every closed constant operator λx.b fixes exactly the class of b.
* In cases 3 and 5, use Ω for a nonhalting computation. [Gate.many](Gate.md) proves infinitely many closed fixed classes for **every** nonempty binary application tree whose leaves are Ω (λq.x), under the outer λx. This includes the single and duplicated cases. The proof checks the safety and use predicates in [Guard](../../../formal/FrontierResearch/Guard.lean). A bounded head conflict alone would not have answered the count question.

## Beyond the specific Ω input

Here is an ordinary argument for the same tree with any closed G having no abstraction reduct. Write C[x] for a tree with leaves G (λq.x), using a fresh q, and form

    D = λd t.C[d d t]         X_b = D D b.

Take infinitely many pairwise distinct closed normal forms b with two leading lambdas, for instance Church numerals. Each X_b unfolds to C[X_b], so is fixed by λx.C[x]. Compare the last-argument argument of [A least term §3](../../resolution/common-output.md#3-a-consequence-and-its-limit).

Every reduct of X_b has one of two shapes. Until the outer application consumes b it is an application with final argument b. After that contraction it has the given tree shape with leaves G′ (λq.V), where G′ is a reduct of G and V a reduct of X_b. To see the second assertion, before D receives its first argument only its copies of G can change. Thus D D first exposes an abstraction with the original tree shape and recursive calls of the form D′ D′ t, for D′ a reduct of D. Any reductions under this abstraction before consuming b replay by substitution of b. Each D′ D′ b is reachable from D D b. The tree links and the leaf applications cannot contract across their heads, since no reduct of G supplies a lambda. This also proves that every reduct of X_b is an application.

If two different tags joined, choose a smallest common reduct. Two pending shapes force identical tags. A pending shape cannot equal an expanded one. The final argument in the expanded case is either an application (a nontrivial tree) or a single lambda with application body (one leaf). Neither has two leading lambdas. In two expanded shapes, the body under the rightmost leaf's binder is a smaller common reduct, removing the fresh vacuous binder. This contradicts minimality. By confluence the fixed classes are distinct.

The last argument is ordinary reasoning beyond the literal Ω Lean check. No result here classifies arbitrary gate contexts. The first remaining test is a context in which the waiting computation is used under a binder, depends on x and admits an independently proved finite count on the waiting branch. Until both counts are controlled, the general upper-bound question stays open.
