# What must the alternatives know about a recursive call?

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7820765893) · [Delayed recovery](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7820848544) · [Transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7820942708) · [Review](../reviews/hidden-state.md)

Here is a finite test independent of proof prices, print schedules and the number of copies of the old input. It compares **two ordinary pieces of syntax**. Failure forces a closed injection of all closed β-classes into the fixed points. Success transfers every fixed point and every period to an equation in which the same state is used for both the body and the recursive call. The test is sharp for collisions of a particular family. Success leaves the general counting problem [open](../research/problem.md).

## 1. Operator and test

Work with finite untyped terms in pure β and take equality to mean β-conversion unless syntax is specified. Let σ(a,n), τ(a,n) be β-normal terms with head a or n, possibly with arguments. Only a,n can occur free. We call these neutral templates. Use an arbitrary body D(b,c,h) with at most the indicated free variables. No normality, linearity or termination is required of D. Take

    F = λx n a c.D(σ(a,n), c, c(x τ(a,n))).

Here D(…) denotes direct capture-free substitution in the body. Assume every reduct of D contains h and b. This is a semantic hypothesis. The **finite test** below only concerns the templates. The cases of an omitted variable are described in §4. D can make copies of h, use it as an operator or feed it to other terms.

Use distinct fresh names n,a₀,a₁,… and define

    m₀=n,       mᵢ₊₁=τ(aᵢ,mᵢ),       bᵢ=σ(aᵢ,mᵢ).

All these terms are neutral normal. Say an expression is **recoverable** if it can be written literally using b₀ and the later names a₁,a₂,…, with no other use of n,a₀. This means each free occurrence of n or a₀ lies inside a whole copy of b₀. Check it by replacing every such copy by a new variable and checking the remaining free names. Compare subterms under binders without capture. For these normal expressions the definition would be unchanged if a β-expression in b₀ and the later names were allowed. In a reduction each substituted b₀ remains intact, even in operator position. A conversion to a normal expression gives a reduction to it.

**Test.** Require b₁ and some mₖ for k≥1 to be recoverable.

* If τ omits n, only b₁ needs checking, since m₂ uses neither old name.
* If τ uses n, test just mₖ. It suffices to try k≤2 when τ also uses a, and k≤1+|b₀| in general. Size counts syntax nodes.
* Failure gives exactly ℵ₀ fixed classes for **every** D satisfying the hypothesis. On success §4 reduces the full count to one with equal templates. For **each** successful pair some suitable D identifies the two plain tagged solutions with tags I and K. That example still has count ℵ₀ by a different tag construction.

These are ordinary proofs. The [Lean test](../experiments/hidden-state/trace.py) covers the abstract transfer on histories.

| σ | τ | result |
| --- | --- | --- |
| a(a n) | a n | failure |
| a n | n | failure |
| a n | a(n n) | failure |
| a(n I) I | a(n I) | success first at k=2 |
| n applied to r arguments I | n I | success first at k=r for r≥1 |
| a n | a n | success at k=1 |

The fourth line shows the need for a delay even with both variables used. Here m₂=a₁ b₀ and b₁=a₁ b₀ I. The last line includes the operator of [Bound arguments](bound-arguments.md#1-the-operator), where the obstacle concerned unbounded costs. Failure here needs no cost bound.

## 2. Why the test is finite

Suppose τ uses n. If m₁ is recoverable, so is b₁ by substitution. Otherwise suppose k>1 is the first recovery. View mₖ as τ(aₖ₋₁,mₖ₋₁), with at least one copy of mₖ₋₁. Choose an old occurrence in that copy which could not be covered inside it. Its covering b₀ in mₖ must strictly contain the entire copy.

In particular |b₀|>|mₖ₋₁|. If τ uses a, the copy cannot contain even a₁, so k=2. If τ omits a and is n itself, a later first recovery is impossible. Otherwise the sizes of mᵢ increase at least by one per step. This proves the indicated bounds.

The same b₀ has form U[mₖ₋₁], with U a closed context allowing multiple uses of its hole. Indeed it is part of the template τ used at the last step, including whole copies at all the n sites inside that part. It cannot contain the new aₖ₋₁ or any variable bound farther outside. If k=2, substitute a₁,m₁ for a₀,n in this identity to get b₁=U[m₂]. If k>2, τ uses only n, so the same substitution gives b₁=U[mₖ]. Either way b₁ is recoverable. All later bᵢ then follow by iterating the expression for b₁, renaming the new argument each time.

## 3. A collision forces recovery

Set

    R = λr q t.q(r r q t),        Δ = R R,        X(v) = Δ F v.

Thus X(v) →* F(X(v)) and all closed v give fixed points. We use a display from X(v) n which follows an actual occurrence under c at each step.

### Keeping one occurrence

For an application X(v) mᵢ, head steps give the literal field

    λaᵢ cᵢ.D(bᵢ, cᵢ, cᵢ(X(v) mᵢ₊₁)).                                  (1)

Every reduct with an outer binder can be reached through this field by [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). Up to the first binder the arities, counting the state, are 4,3,2,2,1. In particular a target of form Δ F′ v′ mᵢ without a leading binder can be reached only at the initial stop with the indicated operands reducing separately.

Inside (1), reductions factor into a reduction of D and independent work in the inserted children. Indeed bᵢ is neutral normal and cᵢ applied to a child has permanent variable head. Neither can supply an abstraction. This also works for simultaneous parallel reduction, contracting inside argument copies before substitution. In the resulting D-reduct at least one h site remains by hypothesis. Each gives a wrapper cᵢ with a reduct of X(v) mᵢ₊₁ as its operand, free of cᵢ. We call these the old wrappers. Additional cᵢ sites are possible.

Every reduct of X(v) n can be continued to nested fields following old wrappers down to a literal terminal

    Δ F′ v′ mⱼ,                    F →* F′,     v →* v′.                (2)

Here are details accounting for copying. Use [parallel rectangles](../formal/FrontierResearch/Directed/Budget.lean#L47). Start with the trivial terminal. Maintain finitely many marked sites, with a full family of old children at each included field. Each such child is either a terminal or itself presented by such a field, with possibly different depths. Across a parallel round the exterior D-reductions preserve at least one site per retained field. Each surviving child has taken at most one internal parallel round. At a terminal the only possibilities outside F′ and v′ are to fire Δ or leave it. If fired, complete its supplies to F″(Δ F″ v″) mⱼ for further reducts F″, v″. To present this as a field, first view F″ applied to a fresh x and mⱼ. It finishes to a reduct of (1) with x in place of X(v), by confluence with the literal F opening. By the factorization just given, old occurrences have exactly x mⱼ₊₁. Substitute the recursive call for x **after** this completion. This gives the next presentation without requiring F normal. Complete the surviving children independently, then continue the induction across the next round using the rectangle. The same argument allows another field to be opened voluntarily at any terminal.

### Following the other tag

Suppose X(u) = X(v) with u and v inequivalent closed tags. Apply to n and complete a join using the preceding presentation from X(v) n. Choose one old route to (2). Read its exact positions from X(u) n. As long as they are old on this side as well, the next selected child is a reduct of X(u) mᵢ₊₁. Reaching (2) in this way would give u →* v′ by the initial arity. This contradicts inequivalence.

At the first disagreement i, a selected cᵢ V from the v side has no old mark on the u side. It cannot be inside a different old child on that side, since those children omit cᵢ. Conversely V cannot contain an old wrapper on that side, since V omits cᵢ too. The copies of bᵢ cannot cover the whole cᵢ V. Thus every occurrence in V of n,a₀,…,aᵢ is inside an intact bᵢ from the u side. These statements concern the enclosing names, with all inner binders renamed apart.

The terminal state mⱼ lies in V. Any occurrence of an older name there is covered by bᵢ **inside mⱼ**. Indeed no strictly larger subterm containing mⱼ at that position is normal, because its immediate parent contains Δ. For j>i+1 a copy of bᵢ₊₁ also occurs in V, by essentiality of b in D at the next field. It too has every older occurrence covered internally because |bᵢ₊₁|≥|bᵢ|. The sizes of the mᵢ are nondecreasing, including the case that τ omits n. If j=i+1 simply form bᵢ₊₁ from mⱼ and aᵢ₊₁.

Replace mᵢ by n and renumber aᵢ,aᵢ₊₁,… from zero. This gives the required recoveries at k=j−i. For precision, mᵢ contains a free name from before aᵢ. In expressions built by substitution of mᵢ into the later templates every occurrence of that exact subtree must be a substituted leaf. It cannot be properly inside another copy of itself or strictly contain one. Nor can it have formed elsewhere with that earlier name. A covering bᵢ meeting such a leaf either contains it or would have to be part of it. In the latter case bᵢ cannot use aᵢ and must use mᵢ, so is at least as large as the leaf. Hence the cover survives replacement, also when τ has dropped n.

This proves necessity. When τ uses n, the terminal argument and §2 alone suffice, independently of essentiality of b. If the test fails, the single closed map λv.Δ F v is injective on all closed β-classes. Countability gives the upper bound. The proof uses no estimate on a price and no assumption that printed terms are fixed.

## 4. On success the whole system transfers

Write the expressions recovered in §1 as

    b₁ = W(a₁,b₀),            mₖ = P(b₀,a₁,…,aₖ₋₁).

Take literal templates obtained by replacing the covering copies. They are normal with variable head. Choose a section α(b),ν(b) with σ(α(b),ν(b)) = b. If the head of σ has r arguments, set that head variable to the r-argument constant returning b and the other variable to I. Use b itself when r=0. Put

    G y = λb a c.D(W(a,b),c,c(y W(a,b)))
    M y = λn a c.D(σ(a,n),c,c(y σ(a,n)))
    L x = λb.x τ(α(b),ν(b)).

These give closed operators by abstraction of their inputs. We claim, on **all** terms,

    F M = M G,          L M = G,          M L Fᵏ⁻¹ = Fᵏ                    (3)

in composition notation. Indeed (M y) m₁ = (G y) b₀ by the identity for W. This gives the first two laws by insertion into F and by the section, respectively. For the last law set X = Fᵏ⁻¹ z at fresh z. Expand X m₁ through k−1 fields. The only earlier data needed are the b₁,…,bₖ₋₁ and the final argument mₖ in z mₖ. All are expressible via b₀ and later names by W and P. Thus X m₁ = T(b₀) openly for some T with the additional parameter z. Substitution of the section now gives X m₁ = (L X) b₀. Inserting in F proves the last law. This does not presume that the next recursive argument m₁ itself is recoverable.

A complete backward history x has F xᵢ₊₁=xᵢ on β-classes at every nonnegative index. On such histories take yᵢ=L xᵢ₊₁. Conversely take xᵢ=M yᵢ. These are inverse and commute with shift. Indeed M L xᵢ₊₁ = xᵢ by the third law, since arbitrarily many predecessors are available. The two other laws give the history equation for y and the reverse construction. The [stdin test](../experiments/hidden-state/trace.py) checks this inference. Thus every least period is preserved, including the **entire** fixed count by constant histories. The test gives no assurance of a finite count for G.

If D has a reduct omitting h, F is constant in β and has exactly one fixed class, its output. If h is essential and b can disappear, take a reduct omitting b. For τ using n we may now replace σ by a, so no mₖ is recoverable and §3 gives the injection for that representative. If τ omits n use the same replacement. Then b₁ and m₂ are recoverable, so (3) gives the transfer. Changing the representative of the operator does not change any fixed or periodic class. No decision procedure for essentiality is being asserted.

## 5. A sharp collision and its full count

Here is one D for **any** successful pair. It identifies two plain tags while retaining a closed injection with a single extra delay. Use I for identity and K for first projection. At free p,q define

    E(b,c) = q p q c b I
    B(b,c,h) = p p q c b I h E(b,c)
    F₀ = λx n a c.B(σ(a,n),c,c(x τ(a,n)))
    f = λp q c b t w v.p p q c b I (c V(t,b)) (B(b,c,w) v)
    g = λp q c b t.B(b,c,c U(t,b)) E(b,c).

Here c U(t,b) means c applied to the whole U(t,b), likewise for V. Install p=f,q=g in B to give D and in F₀ to give F. Every front step passes I again. The argument t is for guarding applications.

### Spelling the two payloads

For θ=I,K form the following open template with p,q still free. Take X₀(θ)=Δ F₀ θ and expand the expression X₀(θ) m₁ by **k** fields, ending at X₀(θ) mₖ₊₁. Explicitly, use the innermost payload

    Zₖ₊₁ = X₀(θ) τ(aₖ,P(b,a₁,…,aₖ₋₁))

and for j=k down to 1 use

    Zⱼ = λaⱼ cⱼ.B(dⱼ,cⱼ,cⱼ Zⱼ₊₁)
    d₀ = b,                       dⱼ = W(aⱼ,dⱼ₋₁).

Keep Z₁ intact except that its old operand Z₂ is guarded. In Z₂ translate every application u v recursively to t û v̂ with t fresh there. Leave the **wrapper c₁** outside that translation. This defines V(t,b) at θ=I and U(t,b) at θ=K. The two generators are closed normal. In particular the whole F₀ inside the guarded syntax has its applications protected. The outer d₁ is neutral normal. This uses direct templates, without inserting any generator into itself.

Supply I at t. A single parallel round inside the old wrapper clears the entire guard, contracting each I û after the chosen inner contractions. The unguarded Z₁ at b=b₀ is exactly the stated expansion with actual F after installation. The exposed states are bⱼ by W. Hence V(I,b₀) = X(I) m₁ and U(I,b₀) = X(K) m₁. The equations also hold after advancing to any later state.

Front expansion in B(b,c,c U(I,b)) and terminal expansion in B(b,c,c V(I,b)) give the common expression

    f f g c b I (c V(I,b)) (B(b,c,c U(I,b)) E(b,c))

at installation. Consequently X(I) = X(K) by (1), despite the distinct normal tags. Essentiality of b and h holds in D. In the front block they are carried into the next stages without inspecting them. More explicitly, in the [field reading](bound-arguments.md#1-the-operator) take the numeral constantly I and the original wrapper to be h itself. Seven head steps carry it intact to the child and five at E append a new child. A nonempty tail is an application whose operator has no abstraction reduct. Finish any partial blocks and read the full stops. At least one b and the old h survive in every finished extension, so neither can have disappeared. All additions are reducts of the two displayed raw prints. Normality of the generators and the tail argument permit finishing even after work in earlier children. No numerical growth is needed.

### One delayed application

Take

    R′ = λu r q t.q(r I r q t),       Δ′ = R′ I R′,      Y(v) = Δ′ F v.

Again Y(v) is fixed. Fix an arbitrary closed v. At level i measure the minimum display depth to

    Δ′ F′ v′ mⱼ,                 F →* F′,     v →* v′,     j=i+depth.

A display follows any choice of one wrapper per finished field with the two binders aᵢ,cᵢ. Use the actual bᵢ states throughout each field and mᵢ₊₁ for the next level. Use infinity if impossible. Each parallel round advancing a source increases the minimum by at most one. Project across the display. The only head step at the terminal is R′ I. Complete the remaining supply and open a field preserving the old operand, as in §3, completing the open operator before inserting the recursive call. F′ and v′ may themselves advance. Complete the exterior separately, retaining the selected wrappers.

Let ρ be the minimum over both raw prints at bᵢ, measured from level i+1, over all i≥0. Suppose it finite. A minimizing print already has a literal first field at that level. It cannot reach the terminal at its root. Its first choice has to be old since any fresh choice costs at least 1+ρ. Thus the guarded operand has a display of depth at most ρ−1. Clear its guard in one round. The remainder has a display of depth at most ρ. All the remaining explicit layers must again use old choices. At the end X(θ) applied to its state must therefore have depth at most ρ. But (1) and every further old call repeat exactly this situation one level deeper. No fresh choice is affordable, and no such plain call can reach the delayed terminal at its root, since it has at most four operands before its binder and the terminal has five. This contradicts finiteness of the display.

Hence ρ is infinite. If Y(w)=Y(v), join after applying to n. Transport the trivial display along the v arm, then prepend the w arm. Read the resulting finite display using the exact head path of Y(w) at each state. A fresh choice is impossible, so eventually Y(w) applied to its state must reach the delayed terminal at the root. Its only five-operand stop is the initial one. Therefore w and v have a common reduct. This gives a closed injection and proves that the **total count is ℵ₀**, allowing divergent tags and all other closed solutions.

## 6. Consequence and next question

A hidden state by itself cannot isolate two classes in the failed cases of §1. In every remaining case the alternatives and the recursive call can use the *same* state after transfer. The sharpness example identifies two members of one family and still misses an injection. A next question is whether a collision in **every** delayed family at the common state can force uniqueness for an arbitrary D with essential h. The comparison estimates in [Bound arguments §3](bound-arguments.md#3-a-condition-forcing-infinitely-many-fixed-points) use additional hypotheses on D and do not imply this. The spectrum in pure β remains open.
