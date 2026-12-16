# Which steps of a return matter?

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7779142045) · [Price](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7779339468) · [Register](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7779461846) · [Obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7779575693) · [Review and tests](../reviews/stored-keys.md)

**Question.** Can the right path in [Key feedback, (4)](key-feedback.md#4-routes-under-a-directed-bound) be allowed to change the stored keys unboundedly without losing the two-point separation?

**Result.** We can allow a path of any length if its contractions cannot specialize to a specified operation. An open register can then advance keys to arbitrarily deep levels within the example. This uses a new countdown in one list and actual residual squares for the negative test. Conversely, already for the equation v = ⟨I,v⟩ there is a closed class where **every spelling** requires a step able to specialize to any prescribed pair of closed abstractions. So this choice of price does not by itself solve the general return problem.

These are informal arguments in finite pure λβ. The upper bound of two with unrestricted trials and the lower bound of two with restricted trials still concern different operators. The [spectrum](../research/problem.md) is open.

## 1. The price and a serial test

Keep [the two lists](key-feedback.md#1-the-two-lists-and-the-upper-bound), with the following changes. We recall F x = ⟨G x,J x⟩, B = G Ω, A = G P, the gate P and its call R →* P. Layout, extra key argument in J, closed bracket compiler, old wrapper a R in the second field and exposure bound c₀ are as in [§2 there](key-feedback.md#2-making-the-keys-visible). All are recalculated for the new programs. The B row is again linked by J to its representative S. In both lists use the normal [A123 generators](finite-without-return.md#2-normal-generators) with the literal Scott expressions

    o = λz s.z = K,        s(t) = λz y.y t

with fresh binders. In particular s(t) needs no normalization on a numeral or a variable. For a free index t use t I (λn.I) in place of the application protector t I I of A123. It reduces to I at each numeral. This permits normal open code for arbitrary computable outputs as there, converting indices inside the program if needed.

An old redex (λx.M) N is **charged** if there is a simultaneous closing substitution for its free names under which both λx.M and N are β-equal to I. Otherwise it is **free**. One parallel round costs one if it contracts at least one charged redex, zero otherwise. The cost of a path is the sum. Define d(V,W) as the least cost from V to a common reduct with W, infinity if none. Only V pays.

* In a residual of a free redex the two components are reducts of simultaneous instances of the original ones. A witness there would pull back by composition, closing extra names arbitrarily. Hence such residuals stay free. This includes contraction under a binder followed by substitution before projecting.
* The rectangle for parallel reductions therefore projects a scheduled path across any forward path without increasing prices. In a one-step square take the complete development of the surviving members of each chosen set on the opposite side. Residuals of the other set give one parallel round, even if copied. Iterate along the path. The same square works with the additive labels and extra marks of [Key feedback §4](key-feedback.md#4-routes-under-a-directed-bound). In particular advancing V cannot increase d, and d satisfies the directed triangle inequality.
* For a free round from a given term take the development of **all old free** redexes. For a charged round develop all old redexes. The result of the given round reduces to this development. Indeed for nested sets of old redexes, work by induction on the source, keeping the chosen sets. At a retained root complete its children and fire the root if selected in the larger set. At a contracted root use substitution on the child completions. This also proves the assertion with additive labels. No decision procedure for freedom is being invoked.

In a finished forest complete one block on every old stage and terminal after this development. For a pair with a finished second field perform these block completions there. In each case take the usual development on the rest of the syntax according to the schedule. Each first redex of a block is free by arity. All the remaining administrative head steps are free as well. Until the last binder there are at least two initial abstractions in the operator. At the last binder the body has no weak head form under any closing of the outside names. For a stage it continues the infinite front expansion and for a terminal it has a stage as operator. The argument uses the installed f₀,g₀ and is independent of the index, key and payload values. The new prints receive no internal developments in this block completion. Each wave thus extends the chosen development. Project the remaining schedule across that extension and iterate. Use the original paid waves even when the projected round has become free. We get cofinality for the given schedule, preserving selected routes in the labelled version.

Use this expression for the raw print of trial i in G, writing t for its numeral.

    V(t) = t Z D D t I K,      D = λv d u j.j I v Z d d u I,
    Z    = λd u j.j I C u,     C = λu w.w decoder(u) I.

Here decoder(u) is normal with u free and reduces on each numeral to the literal trial output by the protected interpreter and bracket abstraction of [§3 there](key-feedback.md#3-what-a-collapse-would-cost). Use the same convention for the other endpoint, which always decodes to Ω. The choice of decoder is local to the print.

Until release the only redex is on the spine, with K the last argument. At successor the two numeral steps and the D block produce

    I I v Z D D t I K

where v is the predecessor. Two identity steps continue the process with v and the original t. At zero one gets I I C t K. After its first identity step the residual is I C t K. In particular i+1 separate rounds with literal I I are required before release. This also holds for parallel reductions since before each step there is just one redex. No earlier stop with last operand K is a reduct of P. By exact weak-head factorization a stop before the pair binder in the gate has last argument E or a reduct of R. The closed normal E differs from K, and R reduces to a pair with a nonnormalizing second list. A binder cannot reach a spine application.

Suppose A = B and put h = d(B,A). Complete the B arm of a minimizing join using its schedule. The old a P on the A side must meet a print in this finished G forest. The original Ω and the Ω outputs are excluded by the pair binder as before. A print of index k can have arisen arbitrarily cheaply. But any path from the raw print to this matched payload must have paid for the k+1 steps above. After them I C t K reduces to the literal x printed. Advance that spelling in the directed comparison with P. We obtain

    d(x,P) ≤ L = h−k−1,      h ≥ k+1.                                    (1)

This replaces the bound using the wave of birth. In particular a free wave can advance the list index but cannot discharge the guarded test.

## 2. The same child at each comparison

For x with a fixedness proof take the data of [Key feedback §4](key-feedback.md#4-routes-under-a-directed-bound),

    a : x →* T(U),             b : x →* U.                                (2)

T denotes the exposed pair with its finished J field and one selected old wrapper. Retain the requirements there on the other payloads and all threaded keys. All auxiliary payloads are convertible to S, keeping enclosing names free. Use ordinary parallel bounds C on the auxiliary keys as there, hence also bounds for d. Require k ≥ C+c₀. The special literal S print with key B requires only c₀. The same two-program recursion applies as in [§1 there](key-feedback.md#1-the-two-lists-and-the-upper-bound).

For (1) regard the transported canonical R route as available at x with bound L. Keep the definition of availability in §4 there with the price of §1 here. The proof of its one-step estimate applies. Specifically, project the priced arm over a and complete at T(U) by the waves of its schedule. The old payloads receive at most L charges each. All key copies from a given parameter to any of its printed occurrences together cost at most L **along that copy's ancestry**. They are bare in the prints. A reduct of R occupying an old auxiliary would give

    h ≤ C + L + c₀

by exposing its pair and using the first key. A reduct of R occupying a new print gives the same inequality directly on its key. The special print in G also gives the contradiction directly. Thus the route selects the indicated U and restricts there to another available route at L. This argument uses the labelled completions and the route of R proved in the cited section. The new Scott indices and closed normal generators leave the exterior wrapper argument unchanged.

Now suppose b has price zero. Pull any available route on U back along b, without increasing its bound. Hence at x the transformation “transport over a, restrict, pull back over b” maps available routes into available routes. Every such route selects the old U. By induction all available routes agree through every finite number of levels. Write α for this unique route on x and ρ for its transport along b to U. Restriction after a gives exactly ρ. These statements use invertibility of transport along a **specified** path.

Here are finite instructions for iterating, also used when b has positive price. Begin with s₀ = U and δ₀ the identity on U. Given δᵢ : U →* sᵢ, project a across b followed by δᵢ using a common labelled square. Finish the exterior field from the T side, retaining the old selection.

    x ── a ─────────→ T(U)
    │                   │
    b then δᵢ           │
    ↓                   ↓
    sᵢ ── pᵢ ───────→ Tᵢ(sᵢ₊₁)

Take δᵢ₊₁ : U →* sᵢ₊₁ to be the restriction of the right-hand path at that very occurrence. Each square uses common initial weights on x and the same additive endpoint. One can reset the weights between squares by the endpoint lemma of §4 there. With b free and (1), the transport of ρ along δᵢ selects this wrapper along pᵢ, with tail the transport along δᵢ₊₁. No further estimate on the keys of Tᵢ is needed.

## 3. The negative trials

Use the three paths p₀,p₁,p₂ inside one another, starting at U. As in [Key feedback §§5–6](key-feedback.md#5-bounding-a-hit-on-the-repeated-route), take K₀ at least one bounding the recursive word sizes of contracted binders along this path, starting with distinct numbers. Write A₀ for the number of active sites of P. Take N = A₀ K₀ plus the length of the prescribed preparation including the old contraction. Compute M₀ as the maximum right depth of a reduct of U within N individual steps.

**Why this allowance works for free b under (1).** Minimize the depth d₀ of a display from U ending at literal P and agreeing, with its canonical continuation, with ρ. Such displays exist by transport from R. Project a minimizing display over the three supplied splits. Each opening adds one level in the projection of the cited §5. The already exposed pairs force the three selected levels. The suffix at s₃ pulls back along δ₃ to a display from U with the same required continuation. Thus at least d₀+3 levels result. The first two binder readings are forced, giving the history bound using K₀.

Use the singleton descent and bounded repair of that section on U. We obtain V within N steps and a compatible display ending in a box P from V, of depth l between d₀ and d₀+1. For the interval argument compare two paths **from x**. One takes b and the repaired display from U. The other takes a followed in the selected payload by that same display from U. Both have route α. Thus the comparison of [Gate intervals §4](gate-intervals.md#4-reading-a-bound-at-the-repaired-spelling) has the same lexical path from V on the two arms. Assign width only to the l+1 selected wrapper edges at the common completion. The initial offsets on entry to V are zero and one. Indeed the old selected wrapper reached via a persists and contributes that first unit, and along b all widths are already inside the displayed copy. The extra width on the shorter path is inside the closed box. Noncrossing bounds l by the right depth of V. This gives d₀ ≤ M₀. The use of (2) on the two arms permits b to be nonempty.

**The actual trial.** Supply squares through p at index M₀+2. Starting at y₀ = U with r₀ the identity, take for the root test at yᵢ the path rᵢ : yᵢ →* sᵢ followed by the three splits pᵢ,pᵢ₊₁,pᵢ₊₂. Use its contracted word bound for the root test of [§6 there](key-feedback.md#6-the-negative-trials-and-the-two-conclusions). At levels below M₀ factor rᵢ followed by pᵢ for the early descent on that choice, giving yᵢ₊₁ and rᵢ₊₁ : yᵢ₊₁ →* sᵢ₊₁ by the actual suffix. Use the [forward cut](labelled-cut.md#2-direction-of-the-cut-comparison) as in that root test. Require the squares, factorizations and negative results at levels 0 through M₀ by finite replay. In particular, a comparison to an arbitrary convertible three-layer term cannot replace these instructions.

In the situation of the preceding bound every compatible root display forces three openings on the current root-test comparison just by the exposed pairs and route agreement. Its positive hit is therefore detected as in §6 there. Before reaching such a root, the cut gives a compatible display shorter by one, because the selected choice is that of ρ transported via δᵢ and pulled back along rᵢ. A positive hit is unavoidable. Thus **no trial with b of price zero supplies (1)**, even if the trial checker does not know the price.

**Two consequences.**

1. If the check accepts any such negative trial, the upper bound of two holds as in [Key feedback §1](key-feedback.md#1-the-two-lists-and-the-upper-bound). Indeed take any fixed x different from P. Joining with its literal F layer supplies (2), including the auxiliary data. The finite sequence of squares is always available by labelled confluence and exterior completion. Each chosen child is a specified reduct of U. The other slots are still convertible to S, including new prints. The early inputs reduce to the chosen children keeping enclosing names free. The root computations terminate and every actual hit would imply x = P. The unrestricted program therefore prints x at a sufficiently large index and gives G x = B, hence x = S. No separation is assumed here. A collapse now requires a trial with positive right price.
2. Instead accept only negative trials with a finite certificate of freedom for each individual step of b, plus the special S trial. For example allow two leading lambdas in the operator or a replay of the final stage or terminal binder forms of §1. These checks are syntactic and sound. Now (1) is impossible, so P and S are distinct. Any other fixed class admitting (2) with its auxiliary requirements and certified b is again S. We lack coverage for all classes.

## 4. A register that advances the stored keys

This is an instance of (2) for the actual modified lists. In G use f,g for the installed normal generators with free a, write Gₜ = g f g t, and put

    Lₜ(M) = f f g t (a M) Gₜ,
    W⁰ₜ = Lₜ(Ω),       Wⁿ⁺¹ₜ = f f g t (a V(t)) (Wⁿ_{s(t)} Gₜ),
    rₙ = λa t.Wⁿₜ,      Bₙ = λa.Wⁿₒ,
    push(r) = λa t.f f g t (a V(t)) (r a s(t) Gₜ).

Here r a s(t) means r applied to a and then to the entire successor expression. Write V for the front print. One block at the deepest old stage advances rₙ to rₙ₊₁ at zero price. Two applications inside push(rₙ) give the same rₙ₊₁. In particular B₀ is B. The ordinary unweighted directed distance from B to Bₙ is at least n. Otherwise continue the shorter comparison to that many ordinary forest waves from B. Their maximum level is less than n. From Bₙ every finished completion retains the stage at level n or its front replacement there. Indeed a stage expansion retains all old tail children at their levels and adds a child. The same assertion for reductions to finished forests follows by the head and tail factorization of A123 §2. This contradicts the maximum level. The directed price d(B,Bₙ) is zero for every n.

Let C[q,u] denote the literal J field after its first front expansion on u, replacing just the new printed payload at the front by q. Then C[S,u] = J u since the new print represents S. Define

    q(r) = ⟨λa.r a o,J S⟩,
    Y = λy r.⟨G(y y r), C[q(r),y y push(r)]⟩,        X(r) = Y Y r.

Use the displayed macros inline. For every n we have q(rₙ) = S and X(push(rₙ)) = X(rₙ₊₁) = X(rₙ). Thus X(rₙ) is fixed. On the left expose that pair and reduce the register in q to give first key Bₙ. Apply rₙ in the pushed register to put X(rₙ₊₁) at the designated slot. On the right advance rₙ to rₙ₊₁ inside X(rₙ).

Starting at n = 0, the squares in §2 can be taken to repeat precisely these comparisons. When projecting a register advance through the pair opening it is copied to the register occurrences in both fields. In q the same front block advances the key. Inside the push it advances at the successor argument. The two applications within push transport that block to the deepest old stage of rₙ₊₁. All this is by the elementary substitution squares, with additive labels. Thus the repeated δ paths on the distinguished slot do carry the register forward, while the keys visible in the front auxiliary reach Bₙ for arbitrarily large n. Uniform unweighted key bounds at these squares would fail.

Even the early input can be read here. On each new opening leave the register applications inside the selected payload pending. The early inputs have form X(r) with r reducing to a register rₙ. No such input reduces to literal P. At either pending weak-head stop before its pair, the last argument reduces from r, which cannot have normal form since rₙ has an infinite deterministic weak-head computation under its two binders. That argument cannot reach the normal E. After the pair binder the application P is impossible. This proves negativity at every such early input. Equivalently, the root computation uses the pending register in a position where P would require a closed normal argument. Taking the indicated squares and early choices therefore identifies X(r₀) with S in both programs. This is a check on the effect of one real register, with no proof that its class lacks simpler comparisons.

## 5. A closed obstruction for every choice of guard

Change the operator in this section to p(v) = ⟨I,v⟩. Call a redex **universal** if its operator and argument can be specialized jointly, up to β, to **each** prescribed pair of closed abstractions. The closing substitution can depend on the prescribed pair. Charge just universal redexes. Again residuals of free redexes stay free. Write dᵤ for this directed distance. We construct a single closed X = p(X) with

    dᵤ(pⁿ(X),X) ≥ n      for every n ≥ 0.                                 (3)

All notation in the following construction is local. With f and g free use

    W(x) = λp.p x I,      H = λx.f x (x W(x)),
    T = λy.g y (y (λx u.u H x)),        C[z] = f T (g W(T) z).

H and T are normal, and the unique succession of redexes gives

    H T → f T (T W(T))
        → f T (g W(T) (W(T) (λx u.u H x)))
        →* C[H T].

This takes six steps. The first redex is universal. To get λx.M and λy.N, substitute λx b.M for f and λy b.N for g using fresh b. The unwanted operands are erased. Define

    dⱼ = λf g.Cʲ[H T],      e(c) = λf g.C[c f g],
    R = λr c.p(r r e(c)),   O = R R,         X = O d₀.

Here p and e are expanded as syntax, so R is normal. We have dⱼ →* dⱼ₊₁ ←* e(dⱼ), and X →* p(O d₁) ←* p(X).

Call pⁿ(O dⱼ) canonical, of offset j−n. The representation is unique by counting the pair binders and the successive f heads in the data. We need two facts.

**Canonical reductions cannot lower the offset.** Strip all old pairs. From O dⱼ to a further m pairs with terminal O dₖ, exact weak-head factorization forces m complete pair openings. Before each pair there are just the two stops O t and (λc.p(O e(c))) t, allowing internal work on their components. Only the first stop can give terminal O dₖ. At the second the operator is a binder and cannot give O. At the first stop R is normal and the O redex itself must survive for that terminal. Thus

    eᵐ(dⱼ) →* dₖ.

The data force k ≥ j+m. For m = 0 this follows by the unique six-step turn, with all enclosing frames normal off the hole. For m > 0 the exposed C frame is rigid. Strip it and inspect eᵐ⁻¹(dⱼ) f g. Each pending stop before the two arguments have been taken ends in the bare g. The target payload is either H T or C applied as a context, neither of which has last argument g. Thus both arguments are taken, giving the next literal frame or the initial j frames, with f and g still distinct variables. Repeat. A frame cannot be matched to H T itself since the frame has permanent head f. This proves the inequality even with advance work under all the data binders.

**Cofinal completions with controlled offset.** From a canonical source, the only old redexes are O and the one H T. For a free round develop O alone. For a charged round develop both. Each choice contains the contracted set of any corresponding round. Complete the data turn if started, unfold the pair and apply the old datum inside e to its two local variables. This gives another canonical term, increasing n by one and j by one plus the price of the round. These waves only need to extend the old developments. Their own prices are irrelevant. By projection across the extension as in §1, any path of price b from a canonical term continues to a canonical spelling with offset increased by b. For this statement one may keep a paid wave after projection even if it has become unnecessary.

Now continue the paid arm of a join in (3) by this rule. Its canonical endpoint has offset −n+b and is reachable from X, whose offset is zero. Monotonicity gives (3).

**No spelling removes the cost.** Suppose v = X has a comparison v →* p(u), v →* u with the second path free of universal steps. Then dᵤ(p(v),v) = 0. Pairing is nonexpansive, so dᵤ(pⁿ(v),v) = 0 for all n. By the directed triangle inequality

    n ≤ dᵤ(pⁿ(X),X) ≤ dᵤ(X,v) + dᵤ(v,X).

The right side is finite and independent of n. This is impossible. Thus for every spelling of this class and every such comparison the right path contains a universal step, hence one chargeable for I I or for any choice of two closed abstraction guards. This result concerns specialization by substitution for outside variables. The f and g of the data need never actually receive those closed arguments inside X.

## 6. Can those substitutions actually occur?

Yes, in a related example. This [further test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7779785281) uses a stricter condition on a charged contraction. Given a redex in a source term, ask whether **for each pair** of closed abstractions some reduction of that term takes a surviving copy of the redex to one with its two components β-equal to the prescribed abstractions. No outside substitutions are allowed. The reduction can depend on the pair. Call this actual price, writing dₐ. A free step remains free on residuals by composition of residual paths. Thus projection and the triangle inequality still work. In a permanent pair field the step has exactly its price inside that field, since other reductions can only happen independently. We do not assume invariance in arbitrary contexts.

Use a closed L with the following property. For variable c and any two closed terms a,b there is a reduct of L c with a finite sequence of pairs visible as syntax, ending in a field c a′ b′ with a′ = a and b′ = b modulo β. Take a recursive stream of pairs, each with this application in the first field, enumerating all pairs of closed terms by the computable term interpreter as in §1. Only a finite stream prefix needs to be exposed. Every reduct L′ of L has the same property by confluence on the open input. The pair fields and variable head persist. A reduction witnessing the property can therefore be replayed on L′ dⱼ, retaining a whole copy of dⱼ at that head up to the indicated application.

Keep H,T,C,dⱼ,e from §5. Put

    Q = L d₀,           p(v) = ⟨Q,v⟩,
    R = λr h c.⟨h c,r r h e(c)⟩,        X = R R L d₀.

R is normal and X = p(X). Take canonical spellings with n pair prefixes, allowing any first fields convertible to Q, and terminal R R L′ dⱼ with L →* L′. Again write j−n for their offset.

In this spelling H T inside the terminal dⱼ has actual price one. Given λx.M and λy.N choose a,b to be the two erasing abstractions from §5. Open the terminal, retaining the first field L′ dⱼ. Use the stream observation and take the two steps of dⱼ a′ b′. Even under j frames one need not contract their heads. The old H T at the bottom has the prescribed components up to β by substitution. These are genuine residuals, including when the old datum has been copied many times. The stream field in which the substitutions occur is permanent, although the specialized redex need not survive all continuations. By repeating each pair in the enumeration and exposing a sufficiently long prefix, any finite list of requests can be witnessed simultaneously in disjoint fields.

Canonical monotonicity again holds. The controller now has three arguments counting its own copy. Earlier stops after one or two contractions have fewer operands and cannot give a canonical terminal. Complete openings still give eᵐ(dⱼ) on the right, independently of all first fields. For the cofinal wave, develop every old redex except the indicated H T in a free wave, and every old redex in a paid wave. The only other old work besides R R is in the prefix fields and L′. Finish the turn if started and take the new pair and data steps of §5. The new first field is convertible to Q and the new consumer parameter is a reduct of L. The offset again increases by exactly the scheduled charge. Hence

    dₐ(pⁿ(X),X) ≥ n.

Pairing by p is nonexpansive because the second field is permanent. The same triangle argument now excludes a right arm of zero actual price at **every** spelling of X. Thus merely restricting arbitrary substitutions to those achievable in the enclosing solution still leaves an obstruction, even if the witness is required for every closed abstraction pair.

## 7. Scope

The first obstruction to the old estimate was unbounded advance in the register. The serial test avoids charging that advance. The new obstruction survives all changes of spelling for a simpler equation. It does not show that this second obstruction can be made to act on the actual B keys of a fixed term for F. In particular a register that merely hides a universal turn somewhere in the solution need never advance any rejected print.

**Next question.** Under an alleged collapse, can repeated right steps really pay for arbitrarily long serial tests in the particular keys whose comparison would permit departure from the selected route? A proof would have to track actual substitutions and survival into those keys. Neither arbitrary open instances nor uses in unrelated permanent fields resolve that question.
