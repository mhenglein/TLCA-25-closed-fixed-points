# Literal Ω and a computable path through fixedness proofs

16–17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7789733122) · [Bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7789770132) · [Transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7789809159) · [Checks](../reviews/literal-exits.md)

**Theorem.** The [literal tree](inert-extensions.md#5-the-smaller-tree-for-actual-fixedness-proofs) has a computable path, also with the rule excluding proper periods. For every n ≥ 2 there is a **computably enumerable confluent** extension of β on ordinary syntax in which h = Ω K cancels and has exactly n closed periodic classes. All of them are fixed. Any prescribed different closed normal tags K,N₀,…,Nₙ₋₁ work, with bᵢ = Ω Nᵢ as the representatives.

The [fresh-symbol result](fixed-portfolios.md#two-coordinates-give-an-enumerable-theory) used two interpretations. Interpreting the closed subterm Ω K independently of β is not available here. We use the literal terms, even when a head computation that assembles one of them never reaches that spelling.

This count **does not hold in pure β**. There h has infinitely many fixed classes. We also prove an obstruction to transferring these counts by representing the quotient with the [normal-generator list](finite-without-return.md#2-normal-generators). For any such representation, an ordinary closed operator with even two of the named labels among its periodic points has infinitely many fixed classes. These are ordinary proofs. [Q001](../research/problem.md) remains open.

## 1. Which terms can change?

Write Ω = δ δ with δ = λx.x x. Reductions of Ω, h and bᵢ leave them unchanged. Each is a zero, meaning a term with no abstraction reduct. A term has prefix k if it β-reduces to hᵏ u for some u, with k successive unary applications. In the following definitions use β-reduction alone.

* An exit of index i and length k is a reduction to hᵏ bᵢ. Call a term with an exit of **positive index** high. The length may be zero.
* A term is low if it has an exit of index 0 or has prefixes of every length.
* Other terms have a finite greatest prefix length called depth.

These properties are disjoint and invariant under β by confluence and rigidity. All high and low closed terms are zeros. Adding h preserves the index of an exit and increases its length by one. It preserves the infinite alternative and increases a finite depth by one. It reflects each of the colours, namely low and the individual high indices.

In a closed term we may replace any closed high or low subterm by another of its colour without changing the colour or, in the remaining case, the depth. Here is the [replacement argument](inert-extensions.md#1-a-family-of-protected-tests) for this choice of tests. For an exit of **positive index** mark the old occurrence and follow it to the exit, ignoring interior steps. All exterior steps replay, since a zero cannot supply a binder. No whole mark can fit in h or strictly inside bᵢ. The only closed zeros inside the symbols are Ω and the whole symbols, and Ω and h are neither high nor low. A surviving mark must occupy a whole suffix with the exit colour, so the replacement also gives an exit with that index. This works in both directions. For a term of finite depth consider a display of a prefix k. No mark can cover any h in that prefix, even as part of a whole suffix, since a marked suffix would give an exit or arbitrarily long prefixes. Thus all k displayed heads replay at the new term. If a longer prefix were then possible, replay back unless a surviving replacement covers a suffix. In that case the original filling at that suffix would also give an exit or arbitrarily long prefixes. This proves depth invariance, and hence invariance of the remaining low colour by exclusion. Its two alternatives need not be invariant separately under replacement. For example the low term b₀ can be replaced by Θ h for Turing's fixed-point combinator Θ, which exposes prefixes of every length.

Consider any finite paths using β and the extra contractions

    h bᵢ → bᵢ       (all i),
    c → b₀          (selected closed low c).

They can occur anywhere, also under binders. We call an occurrence of the first rule with i > 0 a positive step. No algorithm for deciding low is needed in the next two sections.

## 2. A finite path through a divergent computation

Suppose t has an exit of length k. Work on the [unshared closure machine](exit-diamond.md#2-recording-one-lexical-path). At an application save its operand with its environment and enter the operator, at a binder pop the next argument and bind the variable to that closure, and at a variable enter its saved closure. Modify the application rule at an **empty** stack when the operator, with the current environment inlined, has no abstraction reduct.

* If that operator is β-equal to h, count one emission and enter the operand with the same environment and empty stack.
* If it is β-equal to Ω, stop at this very application, without entering either child.

These are the only possibilities on the stated promise. The existence of a binder reduct is tested after inlining the environment, including when the operator is syntactically just a variable. An equivalent description of the selected application is the first push which will stay pending forever in that segment's ordinary weak head computation. This is a mathematical description, with no decision of permanence assumed.

For termination, first take a closed input with its displayed exit. While the root application has an operator capable of reaching a binder, any path to the designated literal exit has to contract at the root at some time. Otherwise the two operators would join and the ability to expose a binder would persist by confluence. The first weak head step along the spine must occur on such a path and can be moved first. More directly factor the path by [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). A restricted suffix alone cannot turn a transient root into a permanent application. Hence the finite head prefix reaches a permanent root. Its operator and operand are convertible separately to the corresponding parts of the exit by confluence. If k > 0 one can restart on the operand with length k−1. At k = 0 one reaches the terminal application with operator convertible to Ω. Inlining saved closures gives exactly these head steps, with the usual application and lookup bookkeeping. This proves finiteness and gives k emissions. For instance δ ((λz.δ) I) can stutter at the head without exposing literal Ω. At an application of this operator we already stop.

### Intervals and noncrossing

Record the counter of emissions so far at each visit. Assign to every visit except the initial one its lexical parent one level up in the original syntax. At an operator or binder body this is the preceding visit. At the root of a saved operand, including after a lookup, use the visit which saved it. For a direct emission use the application visit as the operand's parent, with counter increased by one on entry. Follow these parents back from the terminal application. The intervals [a,b] of counts on right edges, including length zero, partition [0,k] in order from the root. Other edges do not change the count. The number of intervals is at most the right depth of this terminal site in the original term.

For all β-reducts of the same source, **no two intervals cross**, meaning one cannot have [a,b],[c,e] with a < c < b < e. We give the adaptations of [Exit diamond §§2–3](exit-diamond.md#3-all-reducts-at-once).

1. In one β-step delete visits to the contracted push and its immediate pop and lookups of that pop's binding. Every time that syntax is used it consumes the argument immediately. At a later lookup the operand is entered with the environment at that push, exactly as for the inserted copy after substitution. Other saves and their lookup references remain paired, and so do stack sizes at retained visits. At a surviving application each inlined child agrees up to β, by substitution in the paired environments. Thus the special tests agree. A deleted redex is never one of the selected applications since its operator is a binder. We do not stop at a variable before looking it up.
2. Along the path to the terminal, deletion either leaves intervals unchanged or refines the one interval on the contracted application's operand. Entering the substituted copy now takes the lexical route through the body to the substituted occurrence. The counters at the ends are unchanged. Edges strictly inside the operand are preserved. If the route stays in the body only the application and binder edges on the left are lost. There is only one root-to-terminal syntax path, even with multiple uses of the redex.
3. Take the canonical sequence contracting one weak head step at a time until a permanent application is reached, and continuing inside its operand at each emission. The sequence stops at the terminal application. Every interval of any reduct occurs on that sequence. Induct on its length plus the number of emissions. At a permanent root every reduct retains it and reduces its children separately. At an emission use induction on the operand, adding the unit interval and shifting counts. At a stop there is nothing to prove.
4. Otherwise take the first weak head redex of the source. Until contracted, all reductions are internal to its body, operand or trailing arguments. If contracted, move it first by substitution and use induction at the successor. If still present in the proposed reduct, contract it there too. This leaves a reduct of the canonical successor. By item 2 we can lose only the interval on this selected operand, which if used has remained unchanged from the source through the internal work. Indeed its saving push and the counter of entry are retained on this path, and an internal step cannot move the terminal route in or out of the separate operand. This last interval therefore already occurs at the initial term.

Successive partitions on the canonical sequence refine one another. This proves noncrossing. It would not be justified to use the undirected conversion of two unrelated sources to a common term in place of two forward reductions of the **same** source.

## 3. A join with extra contractions

Write rᵢ(R) for the maximum number of right edges from the root of R to an occurrence of literal bᵢ, or 0 if absent. Suppose t has a positive exit hᵏ bᵢ and consider a join

    t →* R ←* hᵈ t,             d ≥ 1,

using the steps of §1 with m₁ and m₂ positive steps respectively. Then bᵢ occurs literally in R, m₂ ≥ d and

    k ≤ d rᵢ(R) + min(m₁,m₂−d).                                         (1)

**Restoring a path.** At the endpoint of one path we can recover a β-only reduct of its starting term by independently replacing some literal b's as follows.

* At bᵢ of positive index insert hᵉ bᵢ where e is at most the number of positive steps on that path.
* At b₀ insert a closed low term.

Initially make no changes. Replay a β-step outside such annotations, copying or erasing them as ordinary substitution requires. Any step internal to an annotated b leaves it unchanged. A new positive contraction adds one to the length already present at its immediate b. Nothing annotated can occur within h or properly within a b. At a low contraction, including h b₀ → b₀, keep the whole previously restored subterm as the new annotation. It is again low by §1. This works also in a binder since each contracted term for an extra step is closed. A positive annotation's length is bounded separately at each occurrence, with no sum over copies.

**Reading R.** It has a high exit of the same index by §1, say with length s. In R and in both restorations, use §2 up to the terminal application of R. The paths outside the annotations agree. Here is the justification.

* Changes at closed zeros preserve the ability of an inlined operator to expose a binder. A weak head computation reaching one cannot have demanded a changed zero. Agreement with h or Ω by β is also preserved in both directions by replay to these rigid terms, in which no whole coloured mark can occur. This applies to all the stored operands on inlining the environments.
* No annotated occurrence can be entered with nonempty stack. The first operand still on that stack would have been saved at an empty stack with an operator unable to expose a binder. Indeed reaching a zero without popping that operand prevents its consumption, contradicting the rule for the first permanent application. With empty stack a whole b can be visited only at the terminal site, and it must be the designated bᵢ.

Thus the two restorations have the **same initial lexical intervals** as R through that site. If it is annotated the remaining route goes inside a closed literal chain with no lookup back out. Otherwise the computation ends there. If the annotations at the site have lengths e₁,e₂, taking zero when absent, then

    s + e₁ = k,                   s + e₂ = k+d.

In particular e₂ > 0, proving the literal occurrence and m₂ ≥ d. The prefix of intervals shared by the two restorations sums to s and has at most rᵢ(R) entries. In the second restoration the first d edges are unit intervals of the original hᵈ prefix, which persists under β. If a shared interval [a,b] had length greater than d, it would be past those edges. Then both [a,b] and [a−d,b−d] occur in β-reducts of t. They cross. This contradicts §2, so s ≤ d rᵢ(R), proving (1).

**Sharp form.** Put r = rᵢ(R). In fact

    k ≤ r + (d−1) max(0,r−d) + min(m₁,m₂−d).                             (2)

Up to the first d intervals each shared interval has length one by the literal prefix on the second restoration. Each remaining one contributes at most d. This gives (2) also when there are fewer than d intervals.

For any r ≥ 0, d ≥ 1 and a ≥ 0 realize equality with m₁ = a, m₂ = a+d. For r ≤ d take t = hʳ (hᵃ bᵢ) and R = hʳ bᵢ, contracting the requisite final layers. For r > d write D = λx.hᵈ x and take

    t = D^(r−d+1) (hᵃ bᵢ),            R = hᵈ (D^(r−d) bᵢ).

After the a final contractions on each side, contract the outermost D on the first. On the second contract the innermost D and erase the d resulting h's on bᵢ. In R the head tags do not contain bᵢ and the path to it has r right edges.

## 4. A theory enumerated by finite proofs

On ordinary syntax define a set S of closed terms by the following **least** rules. The extra steps of the calculus are h bᵢ → bᵢ at all i and c → b₀ for c in S. Include β and allow all steps in arbitrary contexts. Identity steps are harmless.

1. Include b₀. Close S under a forward step. From h x in S include x.
2. For closed t require a finite join t →* R ←* hᵈ t with d ≥ 1 in this calculus and a β-only display from t of length **strictly greater** than

       d |R| + m₁,

   where |R| counts syntax nodes and m₁ counts positive steps on the t arm. Include t.

The set and the step relation are computably enumerable simultaneously. Every use of a step relying on S carries an earlier finite proof of membership. No test for divergence, a permanent push, an incorrect colour or absence of a different proof is performed.

Every element of S is low. Induct on a proof. The forward rule preserves low by §1 applied to the already justified steps. Stripping h reflects low. For the join rule a finite depth is impossible since the depth would agree at R on both paths but differ by d at their starts. A positive exit would violate (1) since no display can exceed its exit length. This induction uses no assumption that a partially generated system cancels or is confluent.

**Confluence.** Two extra steps commute at disjoint sites. At nested sites an outer S term stays in S after the inner step by forward closure. An outer h bᵢ has no nonidentity inner extra step. Overlapping rules at the same site give the same answer since a positive exit cannot be in S. These observations give strong confluence of the extra steps. A β-step inside an S term also preserves S, and a β-step inside h bᵢ changes nothing. At an exterior β-step no whole extra redex can supply a binder. Replay and contract every surviving copy of the closed extra redex on the β side. Thus β and the extra steps commute on peaks, with at most one β-step on the extra side. Their reflexive transitive closures commute by tiling finite diagrams. Confluence follows as in [Inert extensions §2](inert-extensions.md#2-joins-and-the-count). The combined conversion is a λ-theory since all extra redexes are closed.

**Cancellation and count.** Each reduct of h x is h x′ with x reducing to x′, or bᵢ with x reducing to bᵢ. Up to any first root contraction h is rigid and only the operand can change. At such a contraction the operand is already bᵢ or is in S by stripping h from an approved term. Each bᵢ remains unchanged afterwards. The two shapes cannot agree. Thus h cancels by taking a join. The bᵢ are distinct and fixed. At any periodic closed t take a join with hᵈ t. As above, finite depth is impossible. Finite exits give their named answers. In the remaining case t has displays of all lengths so rule 2 applies to this very join. It follows that t equals b₀. This covers every periodic input, including divergent ones.

The enumerable theory therefore supplies a computable path through the literal tree. At each fixedness proof search for equality to a name. Each earlier choice holds in the theory, so the proof rules, including cancellation and the period rule, are sound there. This proves termination of each choice. It does not cover **every** infinite display by a fixed equation. Such coverage for an enumerable theory is impossible by [Inert extensions §3](inert-extensions.md#3-what-it-costs-to-cover-infinite-displays).

## 5. A block obstruction in pure β

We now drop all extra equations. Cancellative h in §4 already has infinitely many fixed classes in β by [the zero case](../formal/FrontierResearch/Address.lean#L321). A possible transfer would encode the quotient by ordinary labels whose **β**-equality implements its equality, then act on those labels. The following result rules this out for the normal-generator implementation even if only two specified values are required and there is no prescription at other inputs.

Let E be any computably enumerable equivalence on closed terms containing β. Use a [normal-generator list J](finite-without-return.md#2-normal-generators) for E. Its links generate E by including all pairs and using a fallback reflexive pair. Call a block a class of E. Suppose that for **each** β-class of inputs in one block D, some closed representative has one of these properties.

* Every reduct can reduce back to that representative.
* Some closed term is absent as a subterm from every reduct of the representative, even under binders.

If a closed observer of periodic points of a closed H returns J u and J v, with u in D and v outside it, then H has countably infinitely many fixed classes. There is no bound on the size of D and no common missing term is required. The conclusion also holds if the two labels are observed under a common finite stack of further injective normal-generator lists.

**Proof.** Assume finite fixed count. On the closed β-classes let Γ be the least equivalence identifying all H-periodic points and compatible with application. Each class represented as in the two tests is a singleton modulo Γ. Indeed a generating change in any context is the replacement of some H-periodic X by another such Y in a closed observation C. Whenever C X gives the tested class, [C013](../research/claims/C013.md) makes C constant after some positive power of H on every closed input. Both points have predecessors of that depth. Thus no generating edge leaves this class. Contexts under binders are included by abstraction. This proves the singleton assertion along all finite zigzags. In particular D remains a whole block after adjoining Γ to E as an equivalence, without taking any additional closure.

The two [A137](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear) tagged solutions of H have the same class by finite count. Consequently the [tagged diamond and list cancellation](local-erasure.md#cancelling-a-list) apply with just H and its periodic points on the right. This gives exactly Γ, since the common tagged value itself is fixed. To recall the direction needed, Γ-equivalent labels can be advanced to a common class by forward changes. In the finished normal-generator lists these changes occur in payloads. The score with weight the indicator of the block D is preserved, since Γ changes and list links both preserve the weight. The two initial scores would be 1 and 0. Equivalently (8) there says the arguments must agree in the least equivalence containing Γ and the links, already impossible. Any further injective lists cancel in Γ first. This contradicts compatibility of Γ with the observer, proving the assertion.

For E the equality of §4, every positive block, at bᵢ with i > 0, consists precisely of the classes

    hᵏ bᵢ           for k ≥ 0.

Colour preservation gives necessity even when a conversion uses open intermediate expressions, by taking a closed join. The contractions give sufficiency. All these representatives are rigid. In any two different named classes one is positive. Thus no closed H retaining even two of the J bᵢ as periodic points can have finite fixed count. This also excludes arbitrary extensions to terms outside the image, including extensions that do not implement the full quotient action.

### Why the representation matters

Extending this last **observer** test at two fixed inputs to arbitrary exact encoders of this same E would already imply the one-or-infinite conjecture. Even allowing one arbitrary injective postcomposition would suffice. To see the limitation, assume H fixes different closed X,Y. Choose different named labels p = J b₀, q = J b₁. Make a second normal-generator list C with just two links repeated,

    ⟨I,p⟩ — ⟨K′,X⟩,             ⟨I,q⟩ — ⟨K′,Y⟩,

where K′ = λx y.x is different from I, independently of the tag K. All four payloads differ in β by projection. Hence U(z) = C ⟨I,z⟩ is a closed injection by the exact kernel and U ∘ J has exactly the same kernel E as J. Yet the observer z ↦ C ⟨K′,z⟩ gives U(p),U(q) at X,Y. A general assertion that this forces infinite fixed count would therefore apply to *any* two distinct fixed points. Conversely the one-or-infinite conjecture implies the test on fixed inputs immediately. This comparison uses only the fixed case of the observer question. It does not produce H or turn the observations themselves into fixed points.

**Remaining question.** Can a different quotient admitting a finite count avoid this obstruction? In a direct realization on normal-generator labels, every named block must contain a representative class escaping both tests, and all named blocks must become connected when the corresponding Γ is adjoined to the links. Neither condition ensures that any λ-term implements the action or that all other closed fixed points have been excluded.
