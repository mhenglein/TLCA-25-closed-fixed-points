# Counting from the first abstraction

14 December 2026 · [A136](../research/approaches/A136.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7708030497) · [Proof checkpoint](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7708352391) · [Review](../reviews/A136.md)

A list program can spend arbitrarily long counting down an index before it prints its answer. Does that cost alone allow a finite number of fixed classes? For the [literal classifier](../research/claims/C021.md), no. Under finite count a single fixed class must contain list entries that still take arbitrarily long to compare **after their first abstraction appears**. The same entries must defeat several tests at once. Section 6 shows why that requirement still allows infinitely many fixed classes.

## 1. The test

Work in finite λβ on closed terms. Fix arbitrary closed E,s,d,t₀. Put tᵢ₊₁ = s tᵢ. The literal list ends are E tᵢ and E (d tᵢ), before reduction. Write C = λx.L(x) for the classifier and L(X) for the abstraction with X inserted. Fixed means C X =β X. Count closed solutions modulo β as in [TLCA 25](../research/problem.md).

Write X ≼ᵢ Y if there is a common reduct reached from X in at most i [parallel rounds](../formal/FrontierResearch/Directed/Budget.lean), with no bound on the path from Y. One round contracts any selection of pre-existing redexes, innermost first. Idle rounds are allowed. The parallel diamond gives two rules by filling a rectangle.

* X ≼ᵢ Y and X →* U imply U ≼ᵢ Y.
* X ≼ᵢ Y and Y ≼ⱼ V imply X ≼ᵢ₊ⱼ V.

For X with an abstraction reduct, A(X) is the **first** abstraction reached by deterministic weak head steps. Stop without reducing its body. Every abstraction reduct of X is reached from A(X) by [exact head factorization](../formal/FrontierResearch/InnerDelay/Paths.lean#L15). Every fixed X has such a first abstraction since X =β L(X).

A step X ↝ᵢ Y requires A(X) to exist and

    A(X) ≼ᵢ L(Y).                                                    (1)

No charge is made before A(X). A step is a relation between literal terms. Changing representatives can change the cost. No computability hypothesis is placed on the set below.

**Theorem.** Suppose a set S of closed terms contains all literal ends. Suppose one natural number b works for all fixed X in S. Each must have a step X ↝ᵦ Y with some Y in S. Then C has countably many pairwise different fixed classes outside all classes represented by S.

See [Covers](../formal/FrontierResearch/InnerDelay/After.lean) and [escape](../formal/FrontierResearch/InnerDelay/Escape.lean#L52). In particular the assumption of [C025](../research/claims/C025.md) implies this one with the same b. Advance the first term of its comparison to A(X). Here even a different unbounded head calculation for each end costs nothing.

For example, if the first abstraction of each fixed end is precisely L(X) at that same end X, take b = 0 and S the literal ends. If finitely many terms fail this condition, for each exception use a finite join with L(X) and take the maximum. The number of terms matters in this argument. A bound on the number of represented classes does not bound these costs.

## 2. The open argument

Write J(p) for the initial stage with payload p. Open the outside binder with the free variable a, so that

    L(X) = λa.J(a X),                   H(P) = λa.J(P a).

H and L denote syntactic insertion. Open terms are used only under the indicated fresh binders. In particular a in P a is the **same** name as the stage uses in a X. We prove a slightly more general statement for any p open in a.

**Projection at the original budget.** If λa.J(p) ≼ᵢ L(Y) then for some M equal to Y or to a literal end and some closed T,

    p ⇒ⁱ a T,                         M →* T.                        (2)

Here ⇒ⁱ allows padding to exactly i rounds. No assumption on the head of p, linearity of a in p or absence from the list is needed. This is [Match.matchOpen](../formal/FrontierResearch/InnerDelay/Match.lean#L89).

Here is how it works. At each level k write Fₖ, Gₖ for the two stage programs with their index already supplied. A stage is Fₖ p R. Its item is Fₖ p Gₖ. Standard stages have payload a X. In the special left stage a block moves the whole p as follows, with Pₖ = E tₖ.

    Fₖ p R →* Fₖ (a Pₖ) ((Fₖ₊₁ p Gₖ₊₁) R).

The displayed computation never uses p as operator. The [left description](../formal/FrontierResearch/InnerDelay/Carry.lean#L64) tracks that position through the bound i, even when p has its own head contractions.

1. Split the path into a weak head prefix and i restricted rounds with exactly the same endpoint. Before the first block consumes p, the operator in the final stage application is itself an application ending in a reduct of p. The two argument splits give that reduction with cost at most i.
2. At the pending binder just before supplying R, the body holds the marked item applied to the pending variable. The operator is an abstraction. Pass to its body, keeping i rounds. In Lean, both descriptions rename the pending variable to a by the same map. This is allowed because the selected term was lifted past the new binder. Renaming the lifted term restores exactly p. A final tail variable after renaming is still a variable. No inference inverts this renaming on an arbitrary term.
3. After the block the mark is in a tail. Every further ordinary block prepends an item to that tail. Passing to its reduct as the last argument costs at most i. An item cannot reduce to a binder, even with the arbitrary payload. Its application to a tail therefore splits into two child paths at the same budget.

On the right use the ordinary description of [Directed.Project](../formal/FrontierResearch/Directed/Project.lean). When the left mark is in a tail, a right variable cannot match its application. A terminal Gₖ either expands into an item and the old tail or still has an operator that can reach a binder. The latter cannot meet an item. At a pending binder the right operator must also be pending. At a visible argument it must also be visible, with ordinary payload a M. These alternatives give [simultaneous induction on stage and tail endpoints](../formal/FrontierResearch/InnerDelay/Match.lean). Each recursive comparison uses a smaller body or child. In the visible case the right reduct has literal shape a T since a is free. This proves (2) without examining an arbitrary selected subterm of a substituted argument.

**Two arbitrary open arguments.** We also need the following ordinary extension for §§6 and 7. If λa.J(p) and λa.J(q) reduce to U with budget i on the left, then after opening binders a proper part V of U satisfies

    p ⇒ⁱ V,        and either q →* V or a M →* V for a literal end M.

Here p and q have at most a free. Equation (2) checked in Lean has the more specific right argument a Y. The extension makes no claim about stripping a head from an arbitrary q.

To prove it, allow any right payload r equal to q or to a M for a literal end M. Write Iₖ(r) = Fₖ r Gₖ. Allow right tails at level k generated by Gₖ, a pending variable, and Iₖ₊₁(r) R for any allowed right tail R at k. On the left select p either at the front or in an item Iₖ₊₁(p) applied to a tail, possibly preceded by ordinary items. Prove the stage and tail statements together by induction on the size of their common reduct. For a stage start with two terms Fₖ r R with their respective payloads and tails. For a tail start with a selected left item somewhere in the tail and an allowed right tail. After opening the outside abstraction the initial comparison is the stage case at level zero.

* At a stage factor both paths as above, with the budget only on the left. Each complete block moves the old payload into the tail and puts a Pₖ at the front, including when the old payload is q. Thus the right descriptions are preserved. If the left selection is now in the tail, use the smaller last argument of the endpoint and apply the tail statement. Otherwise p is still at the front. For a visible left payload the operator is an application, forcing a visible right payload. Its argument is the required V. For a pending left payload the operator is a binder, forcing a pending right payload. Open both with the same fresh name z. Each body starts from a stage with front a Pₖ and tail Iₖ₊₁(r) z using its own former payload r. The left selection is in the first item. Use the stage statement on the smaller body. The two payloads are unchanged by opening this fresh binder.
* For tails, the left operator is an item. No Iₖ₊₁(r) has a binder reduct, even for an arbitrary r, by the head calculation in [Carry.never](../formal/FrontierResearch/InnerDelay/Carry.lean). The endpoint is therefore an application. A right variable cannot match it. For a right Gₖ, a stop before expansion has an operator still able to reach a binder and cannot match the left operator. After expansion the first item contains the ordinary companion payload a (E (d tₖ)) and the remaining tail is Gₖ. This gives the same case as a nonempty right tail. Both applications split into child reductions, as neither item can consume its argument. If the first left item is selected, use the stage statement on the smaller operator at level k+1. Otherwise use the tail statement on the smaller last argument at level k.

Each split preserves the left budget by restriction of the parallel rounds. Opening a binder preserves size of its body. The initial binder and the final visible argument split give the strict size bound on V.

## 3. Forcing the charge inside the first abstraction

The probe itself starts with an abstraction. Put F = λp v.v H(p). Let Pₕ be the [C025 delayed fixed point](../formal/FrontierResearch/Directed/Delay.lean#L41) of F, and put Zₕ = H(Pₕ). Thus

    Pₕ a →* F Pₕ a →* a Zₕ,            Zₕ →* L(Zₕ).

The second calculation reduces under the binder at the payload. Hence Zₕ is [fixed](../formal/FrontierResearch/InnerDelay/Inside.lean#L60). For h = 0 the following argument makes no saving.

For clarity, use I for the identity, Q for the normal code of F and D(q) for the decoder. Write v Iʰ for h applications to I. Set

    U = λv q.D(q) (v Iʰ v q),          N = U under h unused binders,
    Pₕ = N Iʰ N Q,                     Sₕ = U N Q.

All components U,N,Q,I are normal. Each nonidle round before Sₕ removes just one unused binder. With an additional argument a, none of these intermediate shapes is a T, for their operator before the last a is an application. Thus

    Pₕ a ⇒ⁱ a T     implies     i = k+h and Sₕ a ⇒ᵏ a T             (3)

for some k. [Spend.spent](../formal/FrontierResearch/InnerDelay/Spend.lean#L55) checks the exact subtraction. It lifts a single closed forced step to this open application. A parallel reduction of the shifted operator comes from a parallel reduction of the original one. The last variable cannot move. The proof admits idle rounds.

Combine (2) and (3) for p = Pₕ a. From Sₕ a ≼ₖ a M advance the first term to a Zₕ at the same cost. Strip the free head on both sides, then undo the lifts of the two closed terms. The [result](../formal/FrontierResearch/InnerDelay/Drop.lean#L13) is

    Zₕ ≼ᵢ L(Y)     implies     i = k+h and Zₕ ≼ₖ M,                 (4)

where M is Y or a literal end. For any comparison Zₕ ≼ᵢ X the common reduct is already a binder. Thus Zₕ ≼ᵢ A(X). If X ↝ⱼ Y then (4) applies at i+j. This is where starting with a binder matters.

To prove the theorem of §1 take h = b+1 and suppose Zₕ equals some X of S up to β. Minimize i in Zₕ ≼ᵢ X over all such X. It is fixed by conversion. Choose the promised step X ↝ᵦ Y. Equation (4) produces a comparison at k = i+b−h < i to a member of S. This also excludes i = 0. [Adjoin Zₕ](../formal/FrontierResearch/InnerDelay/After.lean#L25) with a larger bound, using Zₕ ↝ⱼ Zₕ for some finite j. Iteration gives the sequence of different classes outside S.

## 4. What happens at a nearest end

Suppose Zₕ ≼ᵣ W at a literal end W with least cost r among all such comparisons. The following conclusions hold **simultaneously**.

1. If Y is any literal end and W ↝ⱼ Y then j ≥ h. Apply (4) at cost r+j. Either alternative compares Zₕ to an end at cost r+j−h, so minimality gives the result. This includes W itself.
2. Suppose A(W) ≼ᵢ X and X ↝ᵦ X. Then i+b ≥ h. For b < h take Zₕ ≼ᵣ₊ᵢ X. Apply the step from X to itself. If it gives another comparison to X, repeat at a strictly smaller cost. The first hit at an end has cost at most r+i+b−h. Use minimality again. See [forced](../formal/FrontierResearch/InnerDelay/Drop.lean#L31) and [distant](../formal/FrontierResearch/InnerDelay/Class.lean#L12). There is no assumption that the minimal costs on different paths share a common reduct.
3. Let B be any set such that for each X ∈ B the deterministic head path reaches L(Y) for some Y ∈ B. For every X ∈ B a comparison A(W) ≼ᵢ X requires i ≥ h. Indeed the steps in B cost zero. For h > 0 repeat as in 2, going from X to the chosen next member each time. This is [Chain.away](../formal/FrontierResearch/InnerDelay/Chain.lean#L58). The terms in B need not be fixed. The set of all T[C/f] with T displaying arbitrarily many unary f layers at a free head has this property by [A133 §5](bare-seed.md#5-detecting-a-meeting-before-the-first-layer). The latter application of open head paths is an ordinary proof.
4. Starting at W, suppose a path of n steps (1) has total cost ≤ bt on **each** nonempty prefix of length t ≤ n, with b < h. Then

       n(h−b) ≤ r.                                                       (5)

   Indeed if the comparison now costs i and the unused allowance is w, maintain i+w ≤ r. At the next step of price j let v be the new unused allowance, so j+v = w+b. Equation (4) gives k+h = i+j and

       k+v = i+w−(h−b) < r.

   It cannot hit a literal end at cost k. Continue to the specified next term. The nonnegative sum starts at r and drops by h−b at every step. This proves [the length bound](../formal/FrontierResearch/InnerDelay/Drop.lean#L46). The step may start afresh at the first abstraction at **every** intermediate term, with no uniform bound on reaching these abstractions.

A nearest end exists whenever Zₕ equals some X with X ↝ᵦ X and b < h. Start at any finite cost to X and repeat the argument in 2. Well-ordering then gives a least cost to an end. For a general end merely equal to Zₕ the four conclusions need not hold at that end.

## 5. One class under finite count

Suppose C has only finitely many fixed classes. Some X = Zₖ equals Zₕ for arbitrarily large h up to β. Choose once and for all a finite j with X ↝ⱼ X. Consequently for each b one can choose h greater than both 2b and j, with Zₕ in this same class, and take a nearest W as above.

In particular [oneClass](../formal/FrontierResearch/InnerDelay/Class.lean#L42) gives a single fixed class, independent of b. For each b it contains a literal end W with all the following properties.

* W has no step of price at most b to **any** literal end.
* A(W) cannot compare within b rounds to **any** Y with Y ↝ᵦ Y.
* Some finite length admits no path from W with all initial averages at most b.

The same W also misses every set in §4.3 within b rounds from A(W). This statement uses the **direction** of comparison. It does not assert that those sets contain no term convertible to W. In particular every individual closed target T eventually fails every fixed comparison budget along these W as b increases. If T is outside the class there is no join. Otherwise T is fixed and T ↝ᵢ T for some i, so the second test eventually applies.

Conversely [one bound per fixed class](../formal/FrontierResearch/InnerDelay/Class.lean#L57) on the prefix averages, allowing a new path for each end and each requested length, suffices for infinitude. An early stop on a nonfixed term can be allowed along the successful paths for this argument. Indeed an application of (4) along a proposed path starting at a nearest end, before the forbidden length is exceeded, must keep reaching terms convertible to Zₕ. This last early-stop variant is an ordinary consequence.

For the construction in [A133 §6](bare-seed.md#6-exactly-two-answers-on-a-family-of-choices), each end reaches L(Y) by head steps for a Y in the set of productive specializations of §4.3. Apply [escapeChain](../formal/FrontierResearch/InnerDelay/Chain.lean#L31) with b = 0. This verifies infinitude outside the entire set given that exact head property, even if computing the element of the enumeration takes arbitrarily long. The presentation algorithm and enumeration remain ordinary proofs.

## 6. Arbitrarily slow entries inside the first abstraction

The following two controls are ordinary proofs. They compare the location of the work. First delay the printing of the outer binder. Then delay the payload inside it. Both examples are injective and have infinitely many fixed classes. In the second example one fixed class meets all the requirements in the three bullets of §5.

Take I = λx.x, K = λx y.x, Ω = (λx.x x)(λx.x x), and Turing's Θ as in [A133](bare-seed.md), with Θ g reducing by weak head steps to g (Θ g). Use the Scott indices

    t₀ = λz f.z,       s = λp z f.f p,       d = I,       R = Θ(λr n.n K r).

For each proposed list program e use Jₑ(p) and Lₑ(X) for the literal templates with that parameter and write Cₑ = λx.Lₑ(x). In each control use C = C_E. Choose bound names fresh on every insertion, except for a which is deliberately bound in the stage body. Put Dₑ = Θ(λy.Lₑ(y)). For the eventual e = E write D = D_E. These are finite expressions with fresh binders. In particular D reaches L(D) by weak head steps. For n = tₘ or d tₘ the head steps of R n reach K, by induction on m.

**First control.** Set

    E = Θ(λe n.R n Dₑ Ω).

The weak head calculation of E n reaches D, then L(D). Thus all ends are fixed and all represent D up to β. The set of literal ends together with D meets the test of §1 with b = 0. The classifier is injective since each list pair is already convertible, by [C021](../research/claims/C021.md). The work before reaching the binder has no common bound, as shown below. Thus no set containing these ends can meet the original C025 assumption at any finite bound, because a comparison with an output must reach an abstraction.

**Second control.** Use a new literal program

    E = Θ(λe n a.Jₑ(R n (a Dₑ) Ω)).

The stage binder here is a, including every use of a in Jₑ. For both n = tₘ and n = I tₘ, the two steps of Θ followed by the substitutions for e and n reach the first abstraction without evaluating n. Thus each end W = E n has first abstraction exactly

    A(W) = λa.J(R n (a D) Ω).

Reduce the payload to a D. This gives L(D), so again every end represents the same fixed class and the classifier is injective. If A(W) ≼ᵢ L(U) for any U, (2) gives

    R n (a D) Ω ⇒ⁱ a T                                             (6)

for some T. For every b there is an m at which (6) for n = tₘ is impossible within 2b rounds, independently of T. This one subfamily suffices to rule out a bound over both kinds of end. Thus W = E tₘ has no step of cost at most 2b even to an arbitrary U. In particular it satisfies the first and third bullets of §5, the third already at length one. For the second, if A(W) ≼ᵦ Y and Y ↝ᵦ Y, the endpoint on the first comparison is an abstraction. So A(W) ≼ᵦ A(Y) and A(W) ≼₂ᵦ L(Y), impossible.

**The lower bounds.** Write dev for complete development, contracting all the redexes present at the start of one round. If a term reaches a binder, or a variable a applied to one argument, in b rounds, its b-fold development has that same outer shape. To see this, if M ⇒ N then N ⇒ dev(M) by the [triangle property](../formal/FrontierResearch/FastestPoint/Development.lean). Use the rectangle on the remaining rounds and induct on b. Both shapes persist under reduction.

For either bound let S(T) = λz f.f T, with fresh binders, and use any closed T as the tail of the index sᵐ T. The term under test is E(sᵐ T) in the first control and R(sᵐ T)(a D) Ω in the second. In both expressions, at the occurrence of sᵐ T the index is only an argument in this first round. In the first control E as written begins with an application. In the second R does too. For m ≥ b ≥ 1, the first development therefore has the form

    M₁[Sᵐ(dev(T))],

with context M₁ independent of T. Indeed dev(s U) = S(dev(U)). The b-fold development has the form

    Mᵦ[S^(m−b+1)(devᵇ(T))].

Here a context may have any number of holes, including zero. To prove the induction step use a fresh x. All free x in P[S(x)] occur as arguments to a bound variable. Filling them with U creates no initial redex. Thus

    dev(P[S(U)]) = dev(P[S(x)])[x := dev(U)].

This follows by induction on the syntax of the marked term, composing substitutions at a root contraction. Use this formula with U equal to the remaining layers of S at the previous step. Development commutes with S, and each surviving x in the new context gives a hole. The identity does not require that any hole survive.

Consequently at the indicated time, the root being a binder and the root being an application with left child a are both independent of T. Each remaining hole contains an abstraction, even when the hole itself is the entire inspected node. If the term with T = t₀ reached its target shape within b rounds, persistence would give that shape in its b-fold development. Independence of T would give the same shape in the b-fold development with T = Θ s, hence a finite reduction to that shape. But with this tail the deterministic head calculation traverses the m successors and then repeats, since Θ s reaches s (Θ s). With the remaining arguments neither control ever reaches a weak head normal form. Exact head factorization excludes the proposed finite reduction. This argument puts no bound on the length of the separate head calculation. The zero-round case follows from the initial syntax. This is the Scott-index argument of [A129](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c30141e5fd054b181a4d56d4585ea075fca2d98e/notes/join-cost.md#9-a-classifier-that-defeats-every-bound-but-has-infinitely-many-fixed-classes), here also applied to a variable-headed target.

**Why the second control still has infinitely many fixed classes.** Use the first family from [A133 §7](bare-seed.md#7-the-fixed-classes-missed-by-the-enumeration), with its notation changed to avoid R. For distinct normal tags eᵢ = λu.u(u(…u)) with i+1 occurrences of u, set

    V = λr t v.v H(r r t),      Pᵢ = V V eᵢ,      Xᵢ = H(Pᵢ).

These are fixed since Pᵢ a →* a Xᵢ. Minimize the size of a common reduct between Xᵢ and any of Xⱼ for j ≠ i, D, or a literal end, over all choices of i and rival. The endpoint must be an abstraction. For D we can therefore start from L(D), for an end of either kind from its displayed A(W), and for Xⱼ from its definition. This is one simultaneous minimum. In particular D itself is a rival even if it should be convertible to Xᵢ. We need no prior separation of D from the Xᵢ.

Apply the two-open-argument result of §2, taking i there to be any finite budget for the left reduction. It exposes a smaller common reduct of Pᵢ a and either a D, an ordinary list payload, Pⱼ a, or R n (a D) Ω. Only the size bound matters here.

Factor the two reductions of exposed payloads by [exact head factorization](../formal/FrontierResearch/WeakHead.lean#L284). Hold a free here. All closed subterms extracted under opened binders stay closed on reducing them. At a head stop of Pᵢ a, the first two possibilities still have operator an application ending in eᵢ and last argument a. The third is (λv.v Xᵢ) a. The last is a Xᵢ. A restricted suffix can reduce a pending body and arguments, and leaves a and the tags unchanged. Thus a comparison with a M gives a smaller join of Xᵢ with M. For Pⱼ a compare the two factored stops at the same endpoint. At the first two stops the operator is an application, forcing both sides into that pair of stops. Their different normal last tags would have to coincide, which is impossible. The restricted suffix at the third stop retains an abstraction as operator. At the fourth it retains the free variable a. These two stops therefore cannot be the stops of the two factorizations. A path contracting the third application is accounted for at the fourth stop. At either of the last two matching stops strip the free head, opening the pending binder if necessary, to get a smaller join of Xᵢ and Xⱼ.

For the extra payload R n (a D) Ω all head stops before consuming Ω retain it as the last argument. Its only reduct is Ω. At the corresponding position on the left there is either the variable a or a reduct of the abstraction Xᵢ. Neither is Ω. On consuming Ω the right side reaches a D, so we again get a smaller join, now with D. Every case contradicts minimality. Thus these Xᵢ are pairwise distinct and all miss the list.

## 7. Disjoint cycles of a prescribed period

This is an [ordinary extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7708561700) of the comparison. Take m ≥ 1. Call a term returning if Cᵐ X =β X. Its least positive return time may be smaller than m.

**Claim.** Let S contain the literal ends. Suppose one natural number b works for all returning members X of S. From every such X require paths of steps (1) of each finite length, with each prefix of length j costing at most bj. The path can leave S. It can end early on a nonreturning term. Then C has countably infinitely many disjoint cycles of **exact** length m with all their classes outside S.

In particular it suffices that every returning X in S has a step costing at most b to another member of S. Iterate until stopping or reaching the requested length. When S consists of the literal ends and none returns, this recovers the period argument of [A024](../research/approaches/A024.md) for arbitrary C021 parameters. When m = 1 it gives the path version of §1.

**The normal tags.** Write H₀ = λp.H(p) for the closed continuation template of §2. Use a closed normal code Q and the decoder D(q) = q J₀ S₀ K I from [C003](../research/claims/C003.md), where J₀,S₀ here are the decoder combinators. The [forward reduction](../formal/FrontierResearch/Generator.lean) D(Q) →* H₀ is essential. Choose c large enough that D(Q) T reduces to the literal H(T) in c rounds for every T, by using that path and one contraction. No work in T is needed.

Choose h > max(b,c). Let the indexing set consist of disjoint rows of m normal tags each, all tags different between and within rows. Use the tags of §6. For each choice i of row and cyclic starting place, let t(i) be the ordered m-tuple starting there. Write σ for moving the first tag to the end. Different i have different last tags. A tuple in an argument list below means m successive arguments. Define the normal terms

    G = λr q x₀ … xₘ₋₁ v.v (D(q) (r Iʰ r q x₁ … xₘ₋₁ x₀)),
    N = G under h unused binders.

For m = 1 the rotated string is just x₀. Both q and r are variables in G, and the decoder constants are normal. Set

    Pᵢ = N Iʰ N Q t(i),          Sᵢ = G N Q t(i),          Xᵢ = H(Pᵢ).

Each Pᵢ a spends h nonidle rounds before reaching Sᵢ a. Its head calculation continues through

    (λv.v (D(Q) P_{σi})) a       →       a (D(Q) P_{σi})       →*       a X_{σi}.

The last path can reduce inside the argument. Thus Xᵢ →* L(X_{σi}) and C X_{σi} =β Xᵢ. Every Xᵢ returns.

**Excluding the set.** Formula (4) holds with Xᵢ on the left at the start and X_{σi} on the left at the end. Indeed the same projection (2) applies. All the arguments in the compulsory prefix, including the tags, are normal. For a target a T this prefix must finish. After paying h, advance Sᵢ a to a X_{σi} for free. Again any comparison starting at Xᵢ reaches a binder, so it can charge just (1).

If any Xᵢ meets S, choose r least among the costs of all comparisons from any Xᵢ to any member of S. The corresponding member returns by conversion. Follow its path requested at length r+1. At each step with current comparison cost p and unused allowance w maintain p+w ≤ r as in §4.4, now changing the index to σi. An alternative hit at a literal end is impossible since its cost would be strictly less than r. Any next term compares to a returning X_{σi} and hence also returns. Thus no early stop is possible. The sum drops by at least one on each of r+1 steps, a contradiction.

**Separating the rotations.** Assume Xᵢ ≼ₚ Xⱼ for some i ≠ j and minimize p across all such pairs. Apply the two-open-argument result of §2 to Pᵢ a and Pⱼ a. The left still has p rounds. A comparison of Pᵢ a to a literal list payload would give X_{σi} equal to an end by (3) with the new restart. Thus Pᵢ a compares to Pⱼ a at cost at most p.

Before the first h nonidle rounds on the left are finished, its whole payload still ends in a and its operator is an application ending in the last tag of t(i). On the right factor the reduction to that same endpoint. Before consuming the last tag the operator ends in the different last tag of t(j). After that consumption the operator is either an abstraction or the free variable a. A restricted suffix preserves these distinctions. Hence the left must have paid h. We have Sᵢ a ≼ₚ₋ₕ Pⱼ a.

Advance the left to a X_{σi}. The right side can match that variable head only from a (D(Q) P_{σj}). Strip a. This gives

    X_{σi} ≼[p−h] D(Q) P_{σj},           X_{σi} ≼[p−h+c] X_{σj}.

Here the square brackets give the budget. The last comparison uses the fixed decoder cost on the **right**. The indices remain distinct and p−h+c < p, contradicting minimality. Thus every row has exactly m different classes and different rows are disjoint. C acts in the direction opposite to σ. The value h was chosen only once for this entire family.

If the bounds are available for each positive period separately, the construction applies at each one. Distinct exact periods cannot share a class. In particular the first control in §6 has infinitely many disjoint cycles at every positive period. For the second control S consisting of the literal ends fails the hypothesis already at length one.

## 8. What is left

This verifies the stronger cost argument of [A133 §7](bare-seed.md#allowing-exceptions-after-the-first-abstraction) and separates the two sufficient conditions on actual programs. The simultaneous requirements of §5 alone are compatible with infinitely many fixed classes. In the other direction the certificate enumeration in [A048 §4](../research/approaches/A048.md#4-why-a-finite-answer-matters) covers every fixed input by one block and has exactly one fixed class. The [general count](../research/questions/Q001.md) is open.

Can a literal classifier have only finitely many fixed classes when one is unlisted? The delayed solutions force listed classes in that case. A separate argument would have to reach the unlisted class or exclude it.
