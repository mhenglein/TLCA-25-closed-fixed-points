# Two closed probes with exactly one jointly available tuple

28 December 2026 · [Question and plan](probes-plan.md) · [Lean source](ClosedKeys.md) · [Review](../../reviews/keys28/probes.md) · [Replay](probes-replay.md)

All equalities in the argument are pure β on finite untyped terms. A solution and a program are closed unless a free name is explicitly displayed. Let δ=λx.x x, Ω=δ δ, π₀=λa b.a, π₁=λa b.b and Kᵢ=Ω πᵢ. Write ⟨a,b⟩=λh.h a b for a Church pair. A return means a positive iterate equals the input. Each coordinate may have its own return time.

## 1. Statement

There are closed F₀, F₁, H, D with the following simultaneous properties.

* (H U) Kᵢ = Fᵢ(U Kᵢ) for every U. D is fixed by H and every periodic point of H equals D.
* A pair (x₀,x₁) with each xᵢ periodic for Fᵢ can be written (U K₀,U K₁) for one U **if and only if** xᵢ = D Kᵢ for both i. Furthermore H U = D exactly when U has that pair of values. This counts tuples coordinatewise. We do not infer equality of arbitrary suppliers from the two observations.
* Separately, every closed term is a possible value at either key by the constant program. Each Fᵢ is injective on β-classes. A closed map injects all closed β-classes into its fixed points, with no value in this injection available together with a return at the other key.
* For every p≥1 each Fᵢ has countably many disjoint cycles of **least period p**. No phase of these cycles is available with any return at the other key.
* More generally, for every closed s there is a closed map I acting at key i such that

      I(x) = Fᵢ(I(s x)),
      I(x) = I(y)  iff  ∃n≥0, sⁿ x = sⁿ y,
      Fᵢᵐ(I(x)) = I(x)  iff  ∃n≥0, sⁿ x = sᵐ⁺ⁿ x.

  The same exclusion applies to every I(x), even for nonperiodic x.

This is `Conclusion.closedProbes` in the [checked input](ClosedKeys.md). There are no compiler, classification or termination hypotheses in that theorem. The counts here are one for H and countably infinite for each Fᵢ. The existence or impossibility of a finite count greater than one for one closed operator remains unresolved.

## 2. A single graph for every return

For closed E let A_E(f) be the actual [C021](../../research/claims/C021.md) list with printer λn.E n f, Church zero as the start, Church successor as the step and the constant zero map as the partner. Write L_f(x) for its inlined output at x, suppressing E. The free name f remains available to the printer. Literal insertion uses fresh binders.

    Fᵢ x = Ω Kᵢ (L_{Kᵢ}(x))
    H U  = λf.Ω f (L_f(U f))
    D    = (λx.H (x x)) (λx.H (x x)).

For k≥0 require E applied to numeral k to give Pₖ. Require P₀=D and every Pₖ to have a returning pair. Every program with a returning pair must be represented up to β among the Pₖ. Section 6 constructs such an E.

For each k the list with f **free** prints Pₖ f against D f. The two opposite expansions of the literal stage identify their list outputs. The head advance sends the old token into the first child. Advancing the tail instead gives the matching child with the partner value. A link lower in the tree lifts by the same expansion on both sides. The implementation is `Loom.frontStep`, `backStep`, `trace`, `pairPrint` and `raise`. Thus H U = H D for every U with a returning pair. This is a β proof under the binder, with no appeal to η or to extensionality.

H D = D provides a returning pair. If U has such a pair then Fᵢ(U Kᵢ)=Fᵢ(D Kᵢ). Every map cancels on its periodic part by advancing to a positive common multiple. Hence U Kᵢ = D Kᵢ. A periodic U for H has a returning pair by commutation, so the same reasoning at H gives U=D. Now all links at Kᵢ have equal ends. By [the kernel criterion](../../formal/FrontierResearch/Links.lean) the list there is injective. The rigid Ω head cancels its arguments, giving injection of Fᵢ. This also proves the converse H U=D ⇒ U Kᵢ=D Kᵢ, since the argument U here has no assumed period.

Two consequences of the construction are used separately below. Every entry at the second key returns there. Every entry at the first key is supplied by some program with a return at the second key. They include all fallback entries and every spelling convertible to a raw endpoint.

## 3. Hiding an arbitrary state

Fix i≠j. Only in this section and the next two, let L denote the static list L_{Kᵢ}. For any closed transition s use

    w(x) = ⟨Ω,x⟩,      T(w) = ⟨Ω,s (w π₁)⟩,
    R = λr w.Ω (w π₀ πᵢ) (L(r r (T w))),
    I(x) = R R w(x).

Both the list data inside R and the operator T are fixed. The exterior key is delayed. In two head steps R R w reaches Ω (w π₀ πᵢ) (L(R R (T w))). Consequently I(x)=Fᵢ(I(s x)). No normalization of x or s is required.

An edit changes any selected occurrences of the **entire** Kᵢ into Kⱼ. Literal Kᵢ and Kⱼ are rigid zeros, each with a single reduct and no abstraction reduct. A β-step on either side can be replayed on the other with the edits carried through, including under binders. This follows by induction on a parallel step with substitution for the root case. The inverse replay uses the reverse edit. Edits can appear at occurrences created by a previous contraction.

Call w safe when every edit of w projects by π₀ to Ω. Every reduct of any w convertible to ⟨Ω,x⟩ is safe. Join it to a reduct of that pair and replay the edit forwards. The outer pair, bound name and Ω in its first slot are unchanged. Edits to the second slot are immaterial. This remains true at each Tⁿ w(x) since this term equals w(sⁿ x).

Consider **every** reduct of R R w. By [weak head factorization](../../formal/FrontierResearch/WeakHead.lean) either the head path stops before the second supply, or both supplies have happened. In the first case the term is Q v with w →* v. Q is either a lambda with body Ω (a π₀ πᵢ) G in its bound name a, or an application of an extra abstraction over such a lambda to some argument. Inside the lambda the prefix is rigid. Edits preserve it since a is still a variable. Thus if v is safe every edit of Q v is convertible to Ω Kᵢ t for some t. No such term can be an Fⱼ image. In the second case the term is

    Ω b p   with   w π₀ πᵢ →* b,     L(R R (T w)) →* p.                (1)

These alternatives are `inspect`. Both have more than 13 syntax nodes, the size of one key. Neither can be an abstraction. These facts apply again with T w at the next level. They require no bound on time spent reducing under Q.

## 4. What survives an edit of a list

Here is the critical lemma `oldPair`. Write L and L′ for arbitrary, possibly different, literal C021 lists. Suppose all reducts of x have more than 13 nodes and none is an abstraction. Suppose L(x) →* p, q is an edit of p, and q = L′(y). Then there are t,z,u such that

    x →* t,      nodes(t) ≤ nodes(p),     z is an edit of t,
    z = u,       u is y or an entry of L′.                               (2)

The edit is attached to a reduct already bounded by the **original** p. A common reduct found later may be much bigger. This distinction is essential for descent.

Start with an open L(a) and put a marker on the free name a. The relation `Ink` follows constructors, allows a whole-key edit, and at that name requires a reduct of a closed value in a specified set. Other names match identically. A binder shifts the name. If the set consists of zeros, any right reduction pulls back through the relation. At a marker all internal work stays in the marker. In the application case a right abstraction must come from an abstraction on the left. The substitution lemma then handles contraction, keeping every copy of a marker. A proof does not need to choose in advance exactly one surviving copy.

First use identical keys and the singleton original input. Pull the path to p back to a reduct of L(a). Then include the changes from p to q. At each marker record as possible origins all edits of reducts t of x with nodes(t)≤nodes(p). A whole-key change cannot straddle a marker, since its 13 nodes cannot contain even one such input reduct. A changed input is still a zero by inverse replay. Pull back the right path from q to a common reduct with L′(y), retaining the recorded origins.

To compare the two lists, follow the old name in the first and allow either the old value or any print in the second. Compare the actual stages using [Stage](../../formal/FrontierResearch/FixedTraces/Stage.lean) and [Track](../../formal/FrontierResearch/FixedTraces/Track.lean). A visible old wrapper gives the claimed right value. Two pending binders open by the same renaming and decrease the size of the first tree. A visible wrapper and a pending binder cannot match. A left child stage cannot have a lambda reduct. If an unfinished right tail tried to match it, its operator could reach a lambda. Pulling that path back gives a contradiction. Thus the right tail must have opened the corresponding child. A stage cannot itself be Ω, since its operator cannot be δ. This prevents a whole-key edit at a child boundary. The formal recursion is `Passage.see`. It keeps the origin in the marked case even at different list data. Mere equality of tree shapes would lose that information.

Now suppose U Kᵢ=I(x) and U Kⱼ returns. Join the former equality and replay the path from U Kᵢ at U Kⱼ. We have a reduct of R R w(x) with an edited copy returning at j. In the pending case the previous section rules this out. In (1), a returning point is an Fⱼ image of a returning predecessor. Cancel the outer head to compare the edited p with the second list there. By (2) a strictly smaller reduct of R R (T w) has an edited copy equal to the old returning predecessor or a returning print. Recurse on the number of nodes. This proves exclusion for arbitrary reductions, without a uniform bound on the time of a join.

## 5. Counting the local values

If I(x)=I(y), take a common reduct and apply the two alternatives of §3. A pending operator has an abstraction reduct and the exposed operator Ω b has none. Two pending terms have a common last operand, giving equality of states at that time. In two exposed terms apply [the literal comparison](../../formal/FrontierResearch/FixedTraces/Select.lean) at the common static list. The left input cannot meet a print, since each print has a supplier with a return at j, excluded by §4. It must meet the other old input at a strictly smaller common reduct. Induct. This gives sⁿ x=sⁿ y for some n by pair projection. The reverse follows by expanding both sides n times. Cancelling Fᵢᵐ gives the formula for returns in §1.

Use s=identity to inject every closed class. To see the cycle statement in one uniform example, use the second projection as s on [a cycle of p packets](../../formal/FrontierResearch/PeriodAmplification/Packets.lean). The projection moves to the preceding position modulo p. A marked packet contains a freely chosen closed label. Packet equality forces equal positions and equal labels. The preceding-position map is one-to-one on the p phases, so equality after a common number of steps already forces agreement at the start. Fᵢ advances in the opposite direction and closes at p. Taking pairwise distinct normal labels supplies infinitely many disjoint cycles for each p, including p=1.

## 6. Supplying the list from finite certificates

We use the existing [finite syntax checker](../../formal/FrontierResearch/Histories.lean), [tree enumeration](../../formal/FrontierResearch/EnumData.lean), [compiled data operations](../../formal/FrontierResearch/Data.lean) and [closed interpreter](../../formal/FrontierResearch/Interpret.lean). The following diagonal calculation is included in the Lean input.

For finite data a put Eₐ = (interpret a) (lit a). Both the syntax of that application and a term β-equal to it can be obtained from a. The template for Fᵢ takes Eₐ as an argument with checked β equality as an operator. Enumerate a finite tree at each Church numeral. A nonempty proposal carries a candidate code for U and two certificates, each containing an exponent minus one and two finite scripts ending at a common reduct. Check the actual syntax of the positive power of that template on U Kᵢ against U Kᵢ. Both period tests must pass. Failure, including the empty tree at zero, gives the code for the fallback branch. All decisions use finite data. No equality decision on arbitrary running programs is required.

Compile the binary procedure that takes a and a numeral, runs the checks, and either interprets the candidate or computes the ordinary self-application fixed point of H built with Eₐ. Choose a encoding a term β-equal to this binary procedure. Then Eₐ supplies exactly its own trial outcomes. The evaluator need only produce the indicated term up to β. The checker uses the actual syntax of its templates. Every closed U has an interpreter code up to β, and every true pair of positive returns admits finite scripts. Coverage up to β suffices for the open link in §2. `Make.compile` discharges this existence requirement.

## 7. Remaining implication

The printer currently identifies the entire joint returning set with the default. It leaves large individual spectra and a single tuple. To obtain a finite nonsingleton by this route, a second pair would have to survive **every** link while the argument still classifies all joint returns. The new comparison excludes even one joint return from each of the embedded histories. Simply designating two of those histories cannot supply a second tuple. A useful next test is whether some returning pair with a different origin can survive a smaller, still complete set of links.
