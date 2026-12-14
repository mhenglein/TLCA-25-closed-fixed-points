# How much can application shorten a comparison?

14 December 2026 · [A129](../research/approaches/A129.md) · [Claim and plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7705192506) · base `a502eb01f5a9d47bbecfdf7a8b2d610fba968819`

**Result.** For F taking at least two values and moving some input, if two different delays give the same fixed class, applying the operator saves each side its own delay up to a constant. [Sections 1 to 5](#1-what-changes-when-we-apply-f) state the exact hypotheses. For the [literal list construction](#6-an-actual-list-endpoint-forced-by-repetition), a sufficiently late repeated delay forces a fixed list entry with a finite obstruction to low average costs. [Section 9](#9-a-classifier-that-defeats-every-bound-but-has-infinitely-many-fixed-classes) shows why this obstruction alone cannot decide the count. [Review and checks](../reviews/A129.md).

## Route before formalizing

For arbitrary F with two inequivalent fixed points in [closed λβ](../research/problem.md), seek evidence that the list of fixed classes must be infinite. For two convertible terms U,V write d(U,V) for the minimum number of parallel rounds from U to a common reduct. The length from V is unrestricted. Compare d(U,V) with d(F U,F V) at representatives of fixed classes. A priori the latter is no larger by congruence.

1. Use the [C025](../research/claims/C025.md) delayed fixed points Xₕ with initial delay h. If a fixed target A has an abstraction reduct, a bounded extra cost at A forces all h compulsory rounds in a comparison. Try to prove the same at a zero, a term with no abstraction reduct. Use the survival of the argument through a nonconstant operation and the precise shape of every proper part of the pending delay. Test identity, open erasure and non-normal targets.
2. Try to prove matching upper and lower bounds on the drop for **arbitrary** fixed targets. Do not infer that their number as terms is bounded from the number of classes. Check uniformity in h, the direction of the rectangular estimate and the effect of applying a power of F.
3. If the gap is forced, test separation and impossibility of such gaps under weaker hypotheses than a left inverse. Check explicitly how a list classifier can satisfy the necessary conditions, including enumerations paying unbounded prices. Separate a sufficient test from the full dichotomy.
4. Check the structural and cost arguments in Lean, read back the quantified results and ask for independent counterexamples. Record any ordinary arguments, failed implications and necessary limits.

## 1. What changes when we apply F?

For a simple example take F = λx.I. For every delay h the fixed point Xₕ below reduces to I. A path to I must spend at least h parallel rounds. Yet F Xₕ and F I both reach I in one round. Thus a single fixed class can have representatives with very different comparison costs.

Use finite closed terms and β alone as in [the question](../research/problem.md). Application associates to the left. Write U ⇒ⁱ V for i [parallel rounds](../formal/FrontierResearch/Directed/Budget.lean). A round may contract redexes already present, including nested ones. It may do nothing. Write U →* V for arbitrary finite reduction. The following definitions refer to literal terms.

* A join at (i,j) means U ⇒ⁱ R and V ⇒ʲ R for **one** R.
* For U =β V, d(U,V) is the least possible i with j unrestricted. Confluence gives a join. The minimum is over natural numbers. In particular d(U,V) = 0 precisely when V →* U.
* Put Δ(U,V) = d(U,V) − d(F U,F V). This is nonnegative by congruence. Neither cost is an invariant of the β-class.

Call F genuine here if it takes two different values on closed classes and moves some closed class. A constant action has just one fixed class. An identity action fixes the distinct Church numerals. Thus any hypothetical finite count above one meets both requirements. See [Zero.genuine](../formal/FrontierResearch/JoinCost/Zero.lean#L18).

**Joint estimate.** For every genuine F there is a natural number b depending only on F. For all h ≠ k the following statements hold for the [C025](../research/claims/C025.md) solutions Xₕ,Xₖ.

1. A join of Xₕ,Xₖ at (i,j) gives a join of F Xₕ,F Xₖ at (i+b−h,j+b−k). Both differences are nonnegative.
2. A join of F Xₕ,F Xₖ at (u,v) gives a join of Xₕ,Xₖ at (u+b+h,v+b+k).

[Grid.shift](../formal/FrontierResearch/JoinCost/Grid.lean#L67) keeps the two paths together. The new common reduct may differ from the old one. The premises include actual joins. If Xₕ and Xₖ are inequivalent there are no joins to transform.

Consequently, whenever Xₕ =β Xₖ and h ≠ k,

    h − b ≤ Δ(Xₕ,Xₖ) ≤ h + b.                                      (1)

The reversed comparison has k in place of h. The minimum **total** i+j decreases by h+k up to an error of at most 2b. Apply the two statements to joins minimizing the total. Minimizing the two directions separately would not justify that inference. See [Loss.uniform](../formal/FrontierResearch/JoinCost/Loss.lean#L48) and [Test.total](../formal/FrontierResearch/JoinCost/Test.lean#L66).

## 2. The forced initial steps

For a closed F use its [normal code](../formal/FrontierResearch/Directed/Delay.lean#L45) Q. Write D(q) = q J S K I for the decoder, so D(Q) →* F. Write v Iʰ for h applications to the identity I. Set

    Hₕ = λv q. D(q) (v Iʰ v q)
    Nₕ = Hₕ under h unused binders
    Xₕ = Nₕ Iʰ Nₕ Q
    Sₕ = Hₕ Nₕ Q.

Every term here is closed. Hₕ, Nₕ, Q and I are normal. Each of the first h nonidle rounds from Xₕ removes exactly one unused binder. With r left, the term is

    P(r,h) = (Hₕ under r unused binders) Iʳ Nₕ Q.

We reach Sₕ = P(0,h) in h rounds. Two contractions give D(Q) Xₕ. Decoding the operator in a fixed number of rounds gives F Xₕ. Thus Xₕ is fixed, and some c works in Sₕ ⇒ᶜ F Xₕ for **all** h. This direction uses the literal restart, with no comparison via a chosen representative. See [Restart.decoder](../formal/FrontierResearch/JoinCost/Restart.lean#L37).

For h ≠ k no P(r,h) equals P(s,k). Their penultimate arguments Nₕ,Nₖ have h+2 and k+2 leading binders. A path from Xₕ either ends at a P(r,h) or spends h rounds and then proceeds from Sₕ. Call U a blocking target if U has no reduct P(r,k) at any indices. For a join from Xₕ to such a target the first h rounds are compulsory, allowing idle rounds to be moved later. [Pair.phase](../formal/FrontierResearch/JoinCost/Pair.lean#L35) and [Delay.spent](../formal/FrontierResearch/JoinCost/Delay.lean#L64) include zero delay.

## 3. A uniform way to reach blocking targets

An abstraction is a blocking target. The issue is a solution that never reaches an abstraction. Call such a closed term a zero.

**Survival at a zero.** Let X be a zero and F genuine. Start with F x, marking a fresh variable x, then fill it with X. A reduction of F X lifts to a reduction of F x with surviving occurrences filled by reducts of X. A marked reduct can never be the abstraction in a contracted redex. [Fill.pull](../formal/FrontierResearch/OpenLabels/Fill.lean) handles copying, deletion and reductions under binders. If all marks disappear, substitution back into the open reduction makes F constant on closed inputs. If the whole result is one marked copy, substitution makes F the identity. Both alternatives are excluded. Thus every reduct of F X contains a **proper** closed zero subterm.

Neither child of P(r,k) has such a subterm, even allowing a whole child. Each individual component is normal. In the left spine each application through the dummy arguments reaches an abstraction. So does the application to Nₖ, since Hₖ has two binders. A closed normal subterm cannot be a zero. Induction up the spine now suffices. Hence F X itself blocks every P(r,k). See [Zero.exclude](../formal/FrontierResearch/JoinCost/Zero.lean#L80) and [Delay.zeroBlock](../formal/FrontierResearch/JoinCost/Delay.lean#L43).

**Early exposure.** Suppose F X can reach an abstraction in i rounds and X cannot. Then F x with x free reaches an abstraction in i rounds, so every F Y can do so in i rounds. To verify this, use the [complete development](../formal/FrontierResearch/FastestPoint/Development.lean) dev, contracting every current redex in one parallel round. If M ⇒ N then N ⇒ dev(M). A reduction from M to an abstraction in i+1 rounds therefore gives one from dev(M) in i rounds, by filling the reduction rectangle after the first round. Before X exposes an abstraction, complete development commutes with filling x, developing its filling at the same time. There is no new initial redex across the edge into that filling. Induct on i. At zero a filled variable by itself cannot be the exposed abstraction. This proves [Expose.pull and before](../formal/FrontierResearch/JoinCost/Expose.lean#L67). The argument uses an actual open reduction.

Suppose **any** Xₕ reaches an abstraction. Choose its least time t. The forced prefix leaves t−h rounds from Sₕ. As Sₕ is an application this number is positive. Its complete development is the first of the two restart contractions, since its three components are normal. It reduces further to F Xₕ. Advancing a source along a reduction cannot increase the minimum time to a binder, by the rectangle argument. Hence F Xₕ reaches one in at most t−h−1 rounds. Apply early exposure, also when h = 0. [Expose.allInputs](../formal/FrontierResearch/JoinCost/Expose.lean#L129) gives one uniform time for F Y over **every** closed Y.

The initial proof via [C002](../research/claims/C002.md) set aside the case of infinitely many fixed classes. The complete development proof removes that restriction. If no Xₕ exposes a binder, the survival argument applies to each Xₕ. This alternative makes no assertion about F Y for unrelated Y. In either case we have a single a such that for each h some blocking target Tₕ satisfies Sₕ ⇒ᵃ Tₕ and F Xₕ →* Tₕ. Use the decoder and allow idle rounds.

## 4. Charging both paths

Consider a join Xₕ ⇒ⁱ R ⇐ʲ Xₖ with h ≠ k. At least one side has passed its forced prefix by the distinct seeds. Suppose the left side has, so Sₕ ⇒^(i−h) R. Tile the two paths from Sₕ, to R and to Tₕ, by parallel diamonds. The common end V satisfies R ⇒ᵃ V and Tₕ ⇒^(i−h) V. Thus Xₖ ⇒^(j+a) V has to pay k rounds too. We have a join of Sₕ,Sₖ at (i+a−h,j+a−k). The other order gives the same budgets. This is the step that avoids a cost growing with the opposite delay.

Forcing the left source through c decoding rounds adds at most c on the right. Forcing the right source likewise adds c on the left. This gives the first assertion with b = a+c. Conversely prepend the two forced prefixes and the c rounds of decoding on each side, padding to the displayed bounds. [Grid.fill and move](../formal/FrontierResearch/JoinCost/Grid.lean#L23) and [Grid.both](../formal/FrontierResearch/JoinCost/Grid.lean#L47) implement these two uses of the rectangle.

## 5. A fixed target, iteration and a limit of the test

For an arbitrary fixed Y, there is bᵧ with

    h − bᵧ ≤ Δ(Xₕ,Y) ≤ h + bᵧ    whenever Xₕ =β Y.

Take T to be an abstraction reduct of Y if possible and F Y otherwise. It blocks by §3. Use the triangle inequality for d, obtained by filling a rectangle at the middle term. The comparison to T costs at most d(Xₕ,Y)+d(Y,T). Remove h rounds on the left and advance Sₕ to F Xₕ for free. Extend on the right by d(T,F Y). Conversely use the explicit restart from Xₕ, compare F Xₕ to F Y and extend by d(F Y,Y). This proves [Loss.target](../formal/FrontierResearch/JoinCost/Loss.lean#L62).

For every n ≥ 1 and closed H, congruence gives

    d(H(Fⁿ U),H(Fⁿ V)) ≤ d(F U,F V).

Thus the **lower** bound on the drop holds after every positive power, even with a common H chosen for that comparison. [Loss.powers](../formal/FrontierResearch/JoinCost/Loss.lean#L35) retains the same budget for all choices. The upper estimate in (1) concerns the first application. A closed power law by itself supplies no bound on the work needed to change representatives. The constant example in §1 satisfies F² U =β F U everywhere.

For finite count above one, let s(i) ≥ i be any sequence of delays. Some Xₛ₍ⱼ₎ equals Xₛ₍ᵢ₎ at arbitrarily large i. At this one j the reverse losses Δ(Xₛ₍ⱼ₎,Xₛ₍ᵢ₎) remain bounded, while the forward losses tend to infinity along the matches. This is [Test.repeated](../formal/FrontierResearch/JoinCost/Test.lean#L17). Even an arbitrary function of the reverse loss bounding the forward loss for each earlier j would therefore exclude this finite case. A function on a finite interval of natural numbers has bounded image. See [Test.infinite](../formal/FrontierResearch/JoinCost/Test.lean#L49).

**Limit.** For genuine F and this sample, the proposed relation at every j is equivalent to saying that each sampled class occurs at only bounded indices. One direction uses (1) with j fixed. In the other direction the comparisons eventually have no equal-class pairs with the chosen earlier term. This explains why a general bound cannot be inferred from the estimate itself.

## 6. An actual list endpoint forced by repetition

Now use the literal [C021](../research/claims/C021.md) classifier C = λx.L(x) with any closed E,s,d,t₀. Its literal ends are E tᵢ and E (d tᵢ) with tᵢ₊₁ = s tᵢ, before any reductions. Write Xₕ for the delayed solutions of C. In this section **C may even be constant on classes**. Its application reaches the literal abstraction L(U) in one round for every U. Therefore we can use L(Xₕ) itself as Tₕ, taking a = c+1. The [projection theorem](../formal/FrontierResearch/Directed/Project.lean#L145) says that a comparison of L(U) with L(V) at cost m gives a comparison of U at cost m with V or with some literal end.

There is one B, independent of h,k, with the following consequence of any match Xₕ =β Xₖ for h > B, k ≠ h. Some literal end equals Xₕ up to β. Let rₕ be the least directed cost from Xₕ to **any** such end. Then

    d(Xₕ,Xₖ) ≥ rₕ + h − B.                                        (2)

To see this, take a join minimizing the left cost i. Go to Sₕ,Sₖ as in §4 and force each source to its literal output in a rounds. This gives a comparison of L(Xₕ),L(Xₖ) at cost i+2a−h. Use B = 2a. Projection back to Xₖ would beat the minimum i. The alternative gives an actual end at cost at most i+B−h, proving (2). See [Ends.charge](../formal/FrontierResearch/JoinCost/Ends.lean#L37).

Choose an end Z realizing rₕ. It is fixed by conversion. The same Z satisfies d(Z,Xₖ) ≥ h−B for **every** other matching delay k, by (2) and the triangle inequality. The [Lean statement](../formal/FrontierResearch/JoinCost/Ends.lean#L53) applies to any comparison witnessing the finite cost. Neither the literal end nor the minimizing join is required to be computable.

## 7. Bounds on the average over each initial segment

Fix one natural number b. A walk of length n from Z consists of closed Y₀ = Z,Y₁,…,Yₙ and comparisons of Yᵢ with L(Yᵢ₊₁) at costs pᵢ. Only the starting term must be a literal end. Require

    p₀ + … + pₜ₋₁ ≤ bt        for each 1 ≤ t ≤ n.                   (3)

For instance b = 2 permits costs 1,3 in this order. Reversing that order fails the first test. At step t the unused amount w is bt minus the sum so far. The next unused amount v satisfies pₜ+v = w+b. The recursive [Walk](../formal/FrontierResearch/JoinCost/Average.lean#L12) uses this equation and starts at zero. A separate path may be chosen for each requested finite length.

**Finite obstruction.** For b = h−1, inequality (3) saves at least one full round per step on average. A strict inequality with h as a real average would not guarantee that saving. Suppose there is a nearest end Z as above, even without a second matching delay. If b < h, no walk from Z satisfying (3) has length rₕ+1.

Start with a comparison from Xₕ to Y₀ at cost i = rₕ. Keep i+w ≤ rₕ. At position t, extending to L(Yₜ₊₁) at cost p, removing h forced rounds and projecting gives a comparison at cost k with

    k+h = i+p,       k+v = i+w+b−h < i+w.

Here i denotes the current comparison cost, independently of the position on the walk. The comparison cannot hit a literal end since k < rₕ. It must continue to the next Y. Thus the nonnegative integer i+w decreases at every step. This proves the obstruction, including rₕ = 0. The checks are [Ends.follow](../formal/FrontierResearch/JoinCost/Ends.lean#L67) and [Average.limit and stop](../formal/FrontierResearch/JoinCost/Average.lean#L16).

The same calculation gives an ordinary refinement for a specified finite path with unequal costs. Put δ₀ = 0 and δₜ = th − (p₀ + … + pₜ₋₁). As long as every nonempty prefix has positive δₜ, induction gives a comparison to Yₜ at cost rₕ−δₜ. At each projection the proposed cost is strictly below rₕ, ruling out any other end. Thus δₜ can never exceed rₕ along such a path. In particular the bound h−1 on all prefix averages rules out length rₕ+1. The weaker numerical test of averages strictly below h could yield just δₜ = 1 throughout, as in the numerical sequence h−1,h,h,…

**Consequences.**

* If h > B and for some b < h **all ends in the class of Xₕ** admit walks of every finite length satisfying (3), then Xₕ differs from every Xₖ with k ≠ h. Indeed there can be no nearest end. In fact Xₕ then misses all literal ends, so the local hypothesis at that h is also necessary for omission when h is positive. [Arbitrarily large such h suffice](../formal/FrontierResearch/JoinCost/Average.lean#L53) for infinitely many classes.
* [One bound per fixed class](../formal/FrontierResearch/JoinCost/Average.lean#L96) suffices for infinitely many fixed classes. Each class may use a different b. Conversely in the finite case, [a single fixed class defeats every b](../formal/FrontierResearch/JoinCost/Average.lean#L85). Pick a class containing arbitrarily large delays. Given b, choose a repeated h larger than both b and B. A nearest end in this class and length rₕ+1 witness the failure. The end and length may depend on b.

## 8. What the average test changes

This section is an ordinary argument. It compares (3) with [C025's competitor sets](../formal/FrontierResearch/Directed/Separate.lean#L12). The Lean statements in §7 use full finite walks.

There is a useful variant with an **early stop**. In a request for n steps allow a shorter walk if its last term is outside the starting fixed class. A walk from a fixed X always has C Y₁ =β X. If Y₁ is fixed, this forces Y₁ =β X. Induction shows that the first departure from the class is exactly the first nonfixed term. For an injective C this departure is impossible, since C Y₁ =β C X implies Y₁ =β X. Without injectivity a nonfixed successor is allowed by C025, and the distinction matters.

The obstruction in §7 still holds with early stops. At each step the decrease forces a comparison to the next Y itself, since a cheaper end is impossible. Thus every Y reached before the contradiction is in the starting class. This proves the same sufficient tests with early stops.

**Equivalence at a common b.** For the literal classifier, a C025 set of competitors at cost b exists if and only if every fixed literal end admits the early-stop version of (3) for every finite length at that b. In particular the new formulation makes no claim to enlarge the class of operators certified by a common bound.

The forward implication follows the successor in the competitor set until n steps have elapsed or the first nonfixed term appears. For the converse we need two facts.

**Redistributing work along a finite path.** Write Dₛ(U) for s successive complete developments, D₀(U) = U. For all U,V,

    d(U,V) ≤ s    iff    V →* Dₛ(U),                                  (4)

interpreting the left side as an actual comparison. A positive left budget can be reduced by one on replacing U with dev(U). Indeed after the first round to P we have P ⇒ dev(U). Fill the rectangle between that step and the remaining path from P. At zero budget one can freely advance U. Iterate, then use the definition at zero. Conversely U ⇒ˢ Dₛ(U).

On a walk satisfying (3), let wₜ be the unspent amount at t. Replace Yₜ by D_{wₜ}(Yₜ), leaving Y₀ unchanged. The second target L(Yₜ₊₁) reaches L(D_{wₜ₊₁}(Yₜ₊₁)) in wₜ₊₁ rounds by congruence. Extending the comparison on the right by the rectangle rule gives

    d(Yₜ,L(D_{wₜ₊₁}(Yₜ₊₁))) ≤ pₜ+wₜ₊₁ = wₜ+b.

By (4) the new right target reduces to D_{wₜ+b}(Yₜ) = D_b(D_{wₜ}(Yₜ)). Applying (4) again leaves cost at most b from D_{wₜ}(Yₜ). Fixedness and every class are preserved. Thus every requested finite path can be taken with **each** cost at most b.

**A finite choice of successors.** For this particular syntax we use the following property, stronger than merely finding some equivalent subterm.

    If L(U) →* R, some closed subterm V of R satisfies U →* V and L(V) →* R.     (5)

Here a closed subterm beneath extra binders is identified with its unshifted syntax. Open the outer binder of L(U), keeping a free. Take a fresh variable x, distinct from a. Replace the *entire original payload* a U by x. Use the [stage terms](../formal/FrontierResearch/Stages.lean#L147) with this generalized payload position, writing

    Hᵢ(p,T) = F tᵢ p T                 Jᵢ(p) = Hᵢ(p,G tᵢ)
    L(U) = λa.J₀(a U)
    Hᵢ(p,T) →* Hᵢ(a (E tᵢ), Jᵢ₊₁(p) T).

F and G here are the two internal programs. Neither contains x. We use only the open neutral payloads p = x and p = a M for closed M. In the second case a remains free during the calculation. The Lean stage lemmas use one free name a and a closed input. Here two names a and x are free. We derive the stage facts for this extra open payload below by repeating the head contractions, also allowing fresh names from pending binders. The last line is the literal weak head block. Its final pending operator is λz.Hᵢ(a (E tᵢ), Jᵢ₊₁(p) z). Use fresh distinct names throughout, including in that body.

**Lifting.** Any reduction under the outer binder lifts to a reduction of J₀(x) with each surviving x independently filled by a V for some U →* V. Expand a parallel step into ordinary steps for this claim. A step within a filling reduces only its argument. A step outside the fillings can be replayed on the marked term, copying or deleting the appropriate fillings on substitution. There can be no step contracting a filling against its surroundings, since its head a is free. Binders are renamed away from a and x. This proves the claim by induction without presupposing any bound on the number of copies.

**Exactly one survivor.** In the marked syntax consider a stage whose payload p is x or an unmarked payload. Its tail consists of zero or more applications of items J to a final unmarked term, allowing a fresh variable as the final term. Each item has payload x or an unmarked payload. Require exactly one of these designated positions, including the front position, to be x. We show by induction on the size of the final reduct that it contains exactly one free x. Include the analogous assertion for a tail containing the mark.

* In a marked tail Jᵢ(p) T the two sides reduce independently since no item reaches a binder. Indeed the head block repeats with a final argument always present. This is the [no-binder proof](../formal/FrontierResearch/Stages.lean#L297) with p allowed to be a variable. Apply induction to the marked child in the strictly smaller subterm. The unmarked child cannot acquire a fresh free variable. In particular, reductions of a final G tᵢ are unrestricted and cannot introduce x. When only the tail carries x, the root substitution for z keeps it once, in the last position of Jᵢ₊₁(p) z.
* For a stage, [factor its reduction](../formal/FrontierResearch/WeakHead.lean#L284) to the exact target into weak head steps and a restricted suffix. Each complete block moves the front payload once into a new item and keeps the old tail once. The new front is unmarked. These formulas follow by the same [head substitutions](../formal/FrontierResearch/Stages.lean#L231) for both forms of p, because p is passed to the [auxiliary program](../formal/FrontierResearch/Stages.lean#L65) as the argument y and its body uses y exactly once. The computation never examines p. Copies of other auxiliary arguments during this head prefix have no x.
* At a stop before consuming p the shape is v p T with v unmarked. At the other stop it is the pending operator above applied to T. The restricted suffix keeps these arguments in place and reduces them separately. If T carries the mark use the strictly smaller final tail. If p = x at the first stop it stays a variable. At the pending stop with p = x, use the induction hypothesis on the final body under the pending binder. The initial body is the stage displayed above with the selected item in its tail over z. Its reduct is strictly smaller than the final application. No identification of z with a is made.

This accounts for the entire restricted suffix, including unrestricted reductions in a pending body. Thus the lifted reduction of J₀(x) ends at a term with exactly one x. If its final filling is a V then V is a closed subterm of R and U →* V. Substitute a V throughout the lifted reduction. This gives a reduction from J₀(a V) to the very same open body of R. Restore the lambda to obtain (5).

Now suppose d(Q,L(U)) ≤ b. By (4) and (5) we can replace U by a closed subterm V of D_b(Q) with d(Q,L(V)) ≤ b. This keeps the next comparison available at its old cost, since U →* V advances its left source. It preserves a possible early stop. There are only finitely many such literal subterms of D_b(Q).

Let B consist of all nonfixed terms and all fixed terms having paths of every requested finite length with per-step bound b, allowing a stop at a nonfixed term, including length zero there. All ends belong to B. For a fixed Q in B there are arbitrarily long requests. Choose the first successor of each path from the same finite list of subterms above. Some V serves for arbitrarily long requests. If V is nonfixed it already belongs to B. If fixed, it represents the class of Q. Long remaining paths can be truncated to any shorter request. A remaining path that has already reached a nonfixed term serves every longer request by the early-stop rule. Hence V also belongs to B. This is exactly C025's successor condition.

The same proof with one starting class at a time gives a separate competitor set for each fixed class. For that version require the set to contain all ends in the chosen class and impose the successor condition only on members of that class. All terms outside the class can be included freely. This explains the role of the quantifiers in §7.


## 9. A classifier that defeats every bound but has infinitely many fixed classes

This ordinary example separates the failure in §7 from the size of the fixed set. All listed ends are fixed and represent a single class. Even the first cost in (3) is unbounded on that class. Nevertheless all sufficiently late delayed solutions are pairwise inequivalent and outside the list.

Use I = λx.x, K = λx y.x, Ω = (λx.x x)(λx.x x), and Turing's Θ with Θ f reducing by weak head steps to f (Θ f). Take

    t₀ = λz f.z                 s = λp z f.f p
    tₘ₊₁ = s tₘ                 d = I
    R = Θ(λr n.n K r)           Eᵧ = λn.R n y Ω.

Use Lᵧ(U) for the literal C021 output with parameters Eᵧ,s,d,t₀, treating y as a free variable and choosing every binder fresh. Set

    W = λy.Lᵧ(y)                A = Θ W
    E = E_A                    C = λx.L_A(x)             L = L_A.

This is finite syntax. Substitution into W gives A →* L(A), say in a rounds. For n equal to tₘ or d tₘ, weak head reduction gives R n →* K by induction on m. Hence E n reaches A on the literal head path, before doing anything inside A. All list pairs therefore link convertible inputs. [C021](../research/claims/C021.md) gives injectivity.

**No common first cost.** For each b, some E tₘ cannot reach an abstraction in b parallel rounds. Otherwise the root of D_b(E tₘ) would always be a binder. Indeed full development in b rounds reaches a reduct of any b-round result, by the same rectangle proof as (4).

Here is the argument for these indices. Write N(U) = λz f.f U using fresh binders. A general appeal to bounded syntax depth for one parallel round would fail, since a tower of identities can vanish in one round. Instead, for m ≥ b ≥ 1 the first development gives

    dev(E (sᵐ T)) = M[Nᵐ(dev(T))],

where sᵐ T denotes m iterated applications of s and M is fixed. This follows by contracting E at the root and using dev(s U) = N(dev(U)). For every closed term U, context P with any number of holes, including none, and x fresh,

    dev(P[N(U)]) = dev(P[N(x)])[x := dev(U)].

All copies of x in P[N(x)] occur as arguments to f. Substitution for x therefore creates no initial redex. Induction on the syntax in the definition of dev gives the equality, using composition of capture-avoiding substitutions at a contracted redex. Newly exposed redexes wait for a later round. Since dev(N(U)) = N(dev(U)), after b rounds the result has the form

    M_b[N^(m−b+1)(D_b(T))]

with context M_b independent of T. To see the induction step, after q rounds, 1 ≤ q < b, put k = m−q+1 ≥ 2. Apply the identity with P = M_q and U = N^(k−1)(D_q(T)). Take M_{q+1} to be dev(M_q[N(x)]) with **each free x** changed to a hole. Each hole now receives N^(k−1)(D_{q+1}(T)). There can be any number of holes. For example P[□] = (λu.K) □ leaves zero holes after development. The result K is then independent of T. The induction makes no assertion that any hole survives.

Thus the root constructor is independent of T. With zero holes the whole term is independent of T, and when the context is just a hole the supplied term still has at least one outer N. Substitute T = Θ s for t₀. Now R (sᵐ (Θ s)) repeats its weak head call forever after consuming the m successors. Thus E (sᵐ (Θ s)) has no binder reduct by weak head factorization. This proves the asserted lower bound, also trivially at b = 0. Every reduct of L(U) is an abstraction. Consequently these fixed ends defeat even a uniform bound for walks of length one.

**Why they still miss the slow solutions.** Any reduct of an actual end E n is either a reduct of A or an application of one of two forms. Its operator is an abstraction, or its last argument is Ω. Indeed factor the reduction into its deterministic weak head prefix and a restricted suffix. Before consuming n the operator is a binder. After that step and before entering A the last argument is Ω, which is rigid. After reaching A the whole result is a reduct of A. The restricted suffix preserves the indicated shapes. Neither pre-A shape equals a P(r,h). The latter has an application as operator and a normal last argument. Neither pre-A shape is itself a binder.

Let c be the decoder cost of §2 for C. Suppose Xₕ =β A and take i = d(Xₕ,A). Advance the target A to L(A), pay h on the left, advance Sₕ freely to L(Xₕ), and apply projection. This gives a comparison at cost j = i+a−h from Xₕ to A or to a literal end. If its endpoint is a reduct of A we get i ≤ j. Otherwise it has one of the two pre-A shapes. It cannot be on the initial prefix of Xₕ. Thus Sₕ reaches it, and we can force Sₕ to L(Xₕ) in c+1 rounds. The rectangle gives a further reduction of the common term in at most c+1 rounds to a binder. That binder must be a reduct of A. Now i ≤ j+c+1. Both cases are impossible for h > a+c+1. Hence all such Xₕ miss the entire list. For h > 0 the local test of §7 now holds vacuously with b = 0. By [Average.separate](../formal/FrontierResearch/JoinCost/Average.lean#L46), after also passing B they are pairwise inequivalent.

**Contrast.** In the [certificate enumeration of A048 §4](../research/approaches/A048.md#4-why-a-finite-answer-matters), all ends are fixed, all represent one class and every solution is covered. C021 gives injectivity there too. The obstruction in §7 applies to that one class. Thus injectivity, one listed fixed class and the failure of every bound in that class hold with either one or infinitely many fixed classes overall.

## 10. Remaining question

[Q001](../research/questions/Q001.md) remains open. The estimates describe necessary costs of a repeated delayed class. They provide no restriction on the number of other classes missed by the family. The example also shows that even failure of all average bounds on the only listed class cannot determine the count. Can a literal classifier have both a repeated delayed class **and** a fixed class not represented by any end, yet only finitely many fixed classes? For this question §6 forces every sufficiently late delayed solution into the list under finiteness. A fixed class outside must then be found by some other argument or be one of the finitely many early exceptions.
