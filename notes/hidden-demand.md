# Complete calls and inputs hidden behind divergence

14 December 2026 · [A131](../research/approaches/A131.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7705843830) · [Checks](../reviews/A131.md)

## 1. Results

Let F be closed with finitely many closed fixed classes modulo β. All terms below are finite. Reductions may go under binders. A term is **solvable** here if it has a head normal form, a string of binders followed by a variable applied to any list of terms.

**If even one fixed point is unsolvable, there is N such that for every n ≥ N the whole Berarducci tree of H(Fⁿ Y) is independent of Y.** This holds simultaneously for all closed H and Y. H can also be omitted. The tree can see a right argument behind an operator with no abstraction reduct, even when the whole term has no weak-head normal form. The conclusion includes a finite count of one. See §5.

Here is the more general path test behind this result. Start at H(Fⁿ z), for z fresh. Use deterministic weak-head steps. One may enter the body of a displayed binder, keeping the variable fresh and free, or an argument of a displayed variable other than z. Allow this extra move, with k ≥ 0.

    M N B₁ … Bₖ    ↦    N       if M[Y/z] has no abstraction reduct
                                for every closed Y.                         (1)

Stop at the first head z, say z D₁ … Dₛ. Paths are finite and need not be computably selected. The negative condition in (1) is a hypothesis.

* For any prescribed closed A, use the two distinct normal tags d,e and terms C, W, V, X of [A130 §2](open-demand.md#2-a-delayed-payload). There is a c ≥ 1 independent of H, n and the path. For every path reaching z, put m = max(0,n−2c). At least m(m+1)/(4c) **earlier head contractions** on the path have active spine

      P Q R S …,       P =β C,      Q =β A,     R =β a,     S =β Vₐ Vₐ I,    (2)

  where P is the abstraction applied to Q and a is d or e. All equalities keep z and every parameter free. Thus P Q R S =β Xₐ is a whole closed fixed point. The tag may vary from segment to segment. One of the two tags accounts for at least half the bound. No normalization assumption on F, A or the arguments is used.
* If n > c, the segment ending at z already contains an earlier step as in (2) with exactly s additional arguments E₁,…,Eₛ, and

      Xₐ E₁ … Eₛ =β z D₁ … Dₛ.                                               (3)

  Every fixed point then has a head normal form with at least one and at most s initial binders. This last test does not require n > 2c.

The numerical bound on projected lists, the agreement at a preserved argument and the arity implication of (3) are kernel checked. The use of labelled reductions and the tree argument are ordinary proofs. No implication from identical trees to β-conversion is used.

## 2. Passing an argument to the next segment

Use the two A130 computations at X_d and X_e. Recall their syntax

    I = λx.x,    C = λp q y.y,     W(t) = t A°(t),     D(t) = t F°(t),
    Vₐ = λu t.D(t) (t C W(t) a (u u t)),
    Xₐ = I C W(I) a (Vₐ Vₐ I).

Here G°(t) puts t before each abstraction. Six special head steps at a call of generation j produce D(I) applied to a call of generation j+1. The second step, the gate, has the four components C, W(I), a, Vₐ Vₐ I. The two closed solutions coincide by the finite range argument. Fix paths to a common U and the date bound c of [A130 §3](open-demand.md#3-a-test-on-three-components).

Cut a path into segments at each descent. A tagged segment includes all the special steps needed to expose the next move, or ends at the gate of the first generation n call on reaching z. At a move (1), first expose the **k+1 exterior application nodes of the original calculation**. Follow the spine from the outside, contracting marked identity wrappers and expanding complete calls only when they hide these nodes. Each such operation is on the head spine. A call at generation n stands for a variable and cannot hide a required application node. Making earlier calls explicit is finite by the layer bound of [A130 §2](open-demand.md#the-two-histories). This identifies the intended argument even if the tagged term initially has unrelated arguments of a guard on its spine. A jump does not split any special block.

In the resulting spine, the function at the chosen position is β-equal to M[Xₐ/z]. Indeed erase designated padding and use Xₐ =β Fʲ Xₐ for the appropriate j at each remaining call. By confluence this function has no abstraction reduct. Hence all reductions preserve these k+1 applications, acting inside the function or the arguments. Weak-head steps act only inside the function. This works with free parameters.

Project both histories out of their initial paths to H U by [A128 §3](demanded-seeds.md#3-projecting-a-prefix-of-a-head-path). Each maintains a residual reduction of dates at most c from the source state to its projected state. Suppose both projected segments started at the same term. At the end, their projected prefixes are comparable by determinism. The two endpoints need not coincide. At the shorter endpoint the k+1 applications already survive. All intervening steps to the longer endpoint keep their arguments **literally unchanged**, even with the common computation's own labels. Thus the next segment starts at the same chosen argument in both projections. The two maintained paths restrict to the argument with their date bounds unchanged. The common labels still use the original letters of H U, with the two inherited labellings given by the original substitutions. There is no new date loss at a jump.

[Slot.meet](../formal/FrontierResearch/HiddenDemand/Slot.lean) proves the endpoint statement on unlabelled terms, with the position numbered by k. A displayed binder or variable gives the usual common child by persistence of that constructor. This proves the induction on segments. If the chosen argument was already available earlier in a segment, nothing requires first descending at that earlier time.

It is important to allow different shorter sides. In Ω (Ω z) take one loop step at each of the two levels before entering its right argument. Starting from the same syntax, precontract one outer loop step on the first side and one inner step on the second. Both starting paths end at the same syntax. Projection deletes the first step on one side and the second step on the other. The two short prefixes belong to opposite sides.

## 3. Counting complete calls

Within each segment select the tag a of the shorter projection. Use the test from [A130 §3](open-demand.md#3-a-test-on-three-components), now on four components with targets

    C, W(I), a, Vₐ Vₐ I.

Specifically P(p,q) requires head abstraction date ≥ q and reductions of the four components to these exact terms with contraction dates ≤ p and final redex dates ≥ q inside the individual targets. Missing components fail. Use the largest attainable score r with p+r ≤ min(q,n), defaulting to zero. Only p < q and p < n can contribute a positive score. The fourth target has one redex, its seed Vₐ Vₐ. Its date at a generation j gate is j. The selected gate scores at least min(j,n) and the opposite gate scores zero. The other special steps still fail on both sides.

The issue is whether ordinary scores agree. A literal copy of a designated seed now fits the fourth target. We need two more facts about the reduction from a component of an ordinary step.

### Dates of the two halves

Use the [labels of A126](first-uses.md#3-reading-the-names-of-required-contractions). Each designated seed of generation j has **both** half roots of date exactly j, even inside an expansion whose parameter has yet to be supplied. Initially the dates are zero. Both halves are closed and normal. In particular the two bound occurrences of u in the first half have their original letter labels. Contracting the seed inserts the second half at these occurrences with the first half's name bracketed. The new root dates are max(j,j+1,0) = j+1. The result label at the newly exposed t-binder has date at least j+1. Substitution from elsewhere into a surrounding term can copy a seed but only adds a label at the root of the copied argument. Even if the argument is the seed, this root is the application, never one of the two abstractions. Contracting around an intact seed has the same property for the result root. Its closed normal halves admit no internal steps. This proves the assertions by induction on the steps, retaining the same generation on copies.

### Excluding marks at positive score

A component starts with complete designated calls, as in [A130](open-demand.md#why-ordinary-tests-agree). Follow its marked tags and seeds in a proposed witness with p < q. The first three targets have no room for them, by the old size and guard argument. In the fourth target a surviving seed must occupy the unique redex. Its generation j must therefore satisfy j ≥ q > p.

* If present from the start of the witness, the seed lies in a complete call. Its guard starts with I C at date at least j. This step is forbidden, so the intact call would still surround the seed, unless the seed too had disappeared.
* If created in the witness, the preceding seed contraction has date j−1. The new t-binder has date at least j and has its parameter waiting. It cannot fire. Expansions inside it or substitutions for an enclosing parameter do not remove this application while preserving the seed. Again at least two redexes would have to remain.

A surviving marked tag outside a seed is also impossible. While its parameter is unresolved, a surrounding t-binder with its argument waiting supplies a redex. Its abstraction has one leading binder with an application for body. Once I is supplied the guard still has I C, C applied to a payload, or λq y.y applied to the tag, until erasure. None of those redexes has the target's half Vₐ as its operator. A step outside the guarded expression can copy or discard it but cannot detach its tag. In particular equal tag sizes alone would not suffice here.

There are therefore no marks in the four targets. Changing all designated tags replays the witness with exactly the same costs and unlabelled targets. This works both ways, yielding equality of the two ordinary scores by [Agreement.ordinary](../formal/FrontierResearch/HiddenDemand/Agreement.lean). We make no claim of test equality when p ≥ q.

### Adding the segments

The [two projection inequalities](open-demand.md#4-losing-at-most-c-across-each-projection) still hold, as their proof commutes reductions one component at a time. If q > c, the path of residuals of dates ≤ c on the target side of the square is empty also for the fourth component. On each segment pay the common event its score minus c with floor zero. The selected projection is a prefix of the other. By [Agreement.pair](../formal/FrontierResearch/HiddenDemand/Agreement.lean) we get

    sum over marked steps of max(0,score−2c) ≤ 2c · h,

where h counts ordinary positive scores on this segment. Add these inequalities. The selected histories still include gates from generations 1 through n in order, since the two sources have identical marked positions and generations, irrespective of their tags. Include the gate at n. The left side is at least m(m+1)/2. This is [Segments.quadratic](../formal/FrontierResearch/HiddenDemand/Segments.lean).

At every counted ordinary event take a positive witness. Since p < n, no generation n seed can open. No seed survives in the targets. The [finite replacement of A130](open-demand.md#5-keeping-z-free) therefore works for the fourth component too, leaving the terminal z free. Removing designated wrappers cannot remove these steps, as I and C are distinct normal forms. This proves (2).

## 4. A solvable fixed point would be necessary

In the last segment use the gate at n, assuming n > c. It must project, and all four components are unchanged on its path to the projected event, since all their redexes have dates above c. The other history has an event at the same common position. Its special steps cannot supply the matching components, so the event is ordinary and earlier than its own last gate. The proof of [A130 §6](open-demand.md#6-the-last-pending-arguments) gives (3) on this segment. It uses the same count of exterior arguments on both sides. This also retains the exclusion there of a final list of syntactically z-free arguments of bounded reduct sizes.

For clarity, if **any** substituted term Mσ applied to s arguments reaches a variable head, M has a head normal form with at most s initial binders. By weak-head factorization take a deterministic path to that variable head. While M itself can take a head step, it forces the next step of this path, by substitution and compatibility with extra arguments. A variable head in M suffices. An exposed binder in M needs an argument since the eventual head is a variable. Consume that argument and continue on its body with the extended substitution. This spends a step of the finite path and one of the s arguments. Confluence allows starting with β-equality to a variable-headed spine. [Arity.terminal](../formal/FrontierResearch/HiddenDemand/Arity.lean) applies this to (3). A closed head normal form must have at least one binder.

The head through its variable, with holes in all arguments, is a finite view. By [A106](visible-recursion.md#1-two-tests-for-infinity) all fixed points agree on these views under finite count. Thus a high path to z implies solvability of **every** fixed point with this same number of leading binders.

## 5. One depth for a tree with applications

Use the [Berarducci tree of Kurz, Petrişan, Severi and de Vries, equation (3.8)](https://lmcs.episciences.org/865/pdf#page=10). Its root displays a variable, a binder or an application M N with M unable to reduce to a binder. Continue in the body or both subterms as appropriate. If none of these forms is reachable the tree is bottom. A displayed root persists under reduction, with its children reducing separately. Confluence therefore makes all finite parts well defined and β-invariant.

A reachable root of these kinds appears on the weak-head path. Factor a reduction by [WeakHead.factor](../formal/FrontierResearch/WeakHead.lean). After its head prefix only the body and spine arguments are reduced. In the application case the left term of the earlier application cannot have an abstraction reduct, since the later left term cannot, and the two are β-equal.

Take any A and put b = c+1. Suppose there is an unsolvable fixed point. For n ≥ b there is no path as in §1 reaching z. In fact we may now allow the move (1) whenever the **open** M cannot reach a binder. If a path to z with these weaker rules existed, take one with fewest right descents. Suppose some M in such a move can expose a binder after filling z. Lift the successful weak-head path up to its first use of the substituted term. An open binder is excluded by assumption. A head variable other than z would persist. An infinite sequence of open steps would persist too. The open calculation must therefore reach head z. These same steps with N and the exterior arguments pending give a path to z with fewer right descents, a contradiction. Thus every move on the chosen path would meet (1).

We spell out why this absence of paths fixes the **whole** tree. Inspect any finite address, using the open term. In a left child of a displayed application, leave the right argument and any exterior arguments pending. The left term can never expose a binder, so its weak-head computation proceeds unchanged with this stack. One can repeat at several consecutive left children. A right child is exactly a descent of the weakened kind just proved safe. A displayed binder is entered with no exterior arguments.

* At every position so reached, an open head z even with arguments would be a forbidden path. Consequently filling z follows all the open weak-head steps, up to a variable or binder if present, and forever in the infinite case.
* An application on this computation whose left term cannot reach a binder remains such an application under filling. Otherwise exposing the filled binder in the left term would force a head z in the open computation with the stack attached, as above. A left term already able to reach a binder keeps that ability.
* It follows that the first displayed root occurs at the same step for every filling, with the same constructor and children given by filling the open children. An infinite path with no such root still has none. In particular the left-child convention never encounters a new binder that could consume the pending suffix.

Induction on the address proves equality of all the trees. Even the weak-head step counts up to first display at each reached node agree for these literal expressions. Taking Y equal to a fixed point identifies the common unclocked tree by β. This result covers infinite trees and the case of infinitely many leading binders.

## 6. Controls and the remaining problem

* F x = Ω x, with Ω = (λx.x x)(λx.x x), has bottom weak-head tree on every output. Each iteration allows a single head contraction and a jump into the right argument. The first z has an empty stack. Thus the fixed count is infinite, also known from [C017](../research/claims/C017.md). Replacing Ω here by (λw.Ω) I gives the same test with erasure.
* With F x = (λw.I) x the fixed class is uniquely I. Jumping into the argument of this redex would falsely give access at every depth. Its operator is a binder, so (1) disallows this.
* Put J = λu a.u u a and P = J J. For F = P, the calculation at P z cycles through (λa.P a) z. Both displayed left terms reach a binder. The whole application has no tree constructor by weak-head factorization. At positive depths Fⁿ z offers no path to z. Yet the argument reappears after every two head steps, and F is a closed λI-term, so [C017](../research/claims/C017.md) gives infinitely many fixed classes. For a constant operator returning Ω the same bottom tree at positive depths coexists with just one fixed class.
* At the [C016](../research/claims/C016.md) data the infinite tree of binders and variables never reaches either slot. Even a uniform bound for all trees would leave their β-classes to separate. This argument supplies no ordinary representative for [A118](finite-interpolation.md#1-result).

Can a comparison follow an argument that is repeatedly **consumed and returned**, without allowing descent through a genuine erasure? The proof here needs a permanent application for the literal agreement at each descent. The [full question](../research/problem.md) remains open.
