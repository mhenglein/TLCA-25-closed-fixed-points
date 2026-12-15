# Forcing an operator to be a power

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719675770) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719727173) · [Systems](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719761669) · [Review](../reviews/forcing-power.md)

**Theorem.** Given any finite set S of closed β-classes, one can choose a closed injection J on *all* classes and a closed zero Z such that Z(J x) = J x. If any closed operator H has two different members of J(S) as periodic points, then for some m ≥ 0

    H z = Zᵐ z      with z free.

Hence every J x is fixed. The same coding prevents a finite simultaneous fixed system from having two different solution tuples in J(S)ⁿ and only finitely many solutions overall. This applies to arbitrary closed terms, including ones with no weak-head normal form.

The order of the choices matters. Even for two given answers, the injection is chosen **before** H. For the same J there are other pairs where the power conclusion fails. An arbitrary operator with two fixed points need not fix their images under this injection. [TLCA 25](../research/problem.md) remains open.

## 1. Stronger form

Use pure β, up to renaming, with no η or ω-rule. A zero has no abstraction reduct. Let E be any computably enumerable list of pairs (a,b) of closed terms, each pair inequivalent. There need be no uniform way of checking this hypothesis. A finite S supplies such a list by taking representatives of every ordered pair of different classes.

We will give one J,Z for E. For every n ≥ 1 and closed H, suppose **both** J a and J b, for one listed pair, occur among the results

    H (J x₁) … (J xₙ)            for arbitrary closed x₁,…,xₙ.

Then for some i and m ≥ 0

    H z₁ … zₙ = Zᵐ zᵢ           with all the z's free.                   (1)

In particular on J(S) all operations returning values in J(S) are constant there or projections. For a partial computable β-invariant classifier total on promised fixed inputs of a given F, one can list **all** pairs of F-fixed inputs receiving unequal labels. The two fixedness certificates and two different reported integers are positive evidence. The chosen J thus works at once for every distinction witnessed by this classifier, even on an infinite domain.

## 2. The stream and two uses of a mark

Write ⟨x,y⟩ = λk.k x y. Use literal templates, with fresh binders.

    D(A,B) = λd s.A (d d ⟨B,s⟩)       T = λt w.⟨w,t t w⟩
    C(x) = T T x                     Rₓ(s) = D(Z,x) D(Z,x) s
    J x = Rₓ(C(x)).

Here Z can initially be any closed zero. The two head steps from C(x) give ⟨x,C(x)⟩, so J x = Z(J x). Every J x is a zero. The orbit comparison of [the two streams](marked-answers.md#1-the-hidden-stream) applies unchanged (T is the normal version at I). In particular J is injective. For clarity, unfold once on both sides of a supposed equality and cancel Z. In a common reduct of the two resulting R terms, an exposed layer has zero operator, whereas a pending application still has an operator reaching a binder. Thus peel matching exposed layers until the two pending final arguments meet. They are reducts of streams already prefixed by the respective digits, which must then agree.

Suppose H on one tuple of J-values gives J a. Join the two sides by reduction. On H's side follow the n inputs as disjoint marks labelled by their indices. An internal contraction stays inside the mark. At a contraction elsewhere a mark can move, be copied or be erased, but it cannot provide a binder. The marked terms are closed zeros. The path therefore projects to an open reduction from H z₁ … zₙ, replacing each surviving mark by its variable and omitting internal steps. Conversely it replays with arbitrary fillings. In particular, a term with several zero fillings reaches an abstraction iff it does so with any other zero fillings, by projection in each direction.

On the J a side we can advance the join to a term of the form

    A₁ ( … (Aₘ (D(B,u) D(B′,v) L)) … ),                                (2)

where all A's, B,B′ are reducts of Z. Both u,v are reducts of a. L is a finite prefix of digits ending in C(w), with each digit and w a reduct of a. Copies can differ. To verify cofinality, take a full parallel development of a term of this form. Besides steps inside the displayed parameters, this contracts D D and T T. Consume the two pending binders to give another such form. These rounds overtake any finite path by the [triangle and parallel diamond argument](regular-separation.md#5-the-proposed-general-separator-is-false). A competing path of r positive rounds needs at most r−1 more after a full development, and pushing these past the extra steps preserves that bound. Initially m and the prefix length can be zero. Continue the tracking on the other side throughout.

**Right spine.** If a mark occupies the whole of (2) or any successive right child down to and including D D L, the open expression has form

    P₁(z) ( … (Pₕ(z) zᵢ) … ),                                          (3)

writing z for the tuple. Each Pⱼ is a zero when the variables receive any closed zeros, by the projection argument. When the displayed A's contain no marks, (3) gives (1).

**Digit.** Otherwise the only possible marks are in the Z parameters or in digit parameters, including w. Indeed D D and T T have abstraction reducts, as do C and all pairs. The remaining parts of the templates are binders, open fragments referring to a local binder, or normal. In particular v in the **second** D gives an open expression V(z) after projection. Its marks are closed and v has no free occurrence of the local d,s. Thus V is independent of those binders.

For any other tuple J y giving J b, replay (2). The outer heads and the two heads from the D bodies are still zeros. Strip the outer layers against J b = Z(J b). Unfold the D pair twice. The first unfolding duplicates the second D. The second prepends V(J y) to the stream, and every subsequent unfolding prepends that same value. At each of these two unfoldings cancel the zero operators against the corresponding Z on the other side. Now the common-reduct comparison with J b gives V(J y) = b by first projection, after unfolding J b at least once. The same V recovers the digit for every tuple giving any J value.

## 3. Preventing recovery

The width of a term is the largest number of disjoint β-redex occurrences. Suppose Z has cofinally bounded width. Choose the least bound k attainable again below every reduct. There is a reduct Z* all of whose reducts have width at least k, since otherwise k−1 suffices. Here k ≥ 1, since a closed zero cannot have a normal form.

In H's inputs start with the template using Z* instead of Z. Every reduct of each marked input has width greater than k. Factor the path at a pending or exposed application as in §2. A pending final stream still has a redex, since it can expose arbitrarily many nested pairs and no finite normal form has this property. Its operator still contains a reduct of Z* from a D body, even after development under the pending binder. More explicitly, a pending binder has body A U where A descends from Z* and preserves this position as a zero. In the earlier D D stop both D's still contain such a head. At an exposed stop there is an outer reduct of Z* and an inner R reduct, which is a closed zero. These alternatives follow by factoring the two head steps as in [A108](closed-choices.md#carrying-an-argument-around-the-recursion). Thus by reducing each displayed A in (2) to width ≤ k we avoid marks there. The spine case gives (1).

For the promised Z, use a program searching on its own syntax for a listed pair and two input tuples for which the **same** closed V returns a,b respectively on applying V to the two tuples of J-values. Search over all positive arities and finite conversion certificates. If successful return K I = λw.I, where I = λx.x. This would make **every** J x equal to I by one unfolding. The returns would agree, contrary to the hypothesis on E. Hence the search never succeeds. This excludes the digit case simultaneously for all H.

Here are implementation details ensuring the required width and divergence. A stage is W W s(e,i), where e codes W and i is a natural number.

    W = λw s.s B w                 s(e,i) = λc w.c P w ē ī

Use normal numerals and P = λx y.x y. The closed normal code B is obtained by [guarding every application](regular-separation.md#2-fixed-points-indexed-by-binary-words) of the step program. B P restores that program. Given w,e,i, it builds syntax for the *initial* application using e, checks the ith finite certificate, and returns λw.I on success or w w s(e,i+1) on failure. This uses ordinary λ-representation of a total numerical check, with the code of E's enumerator fixed before W. No general argument needs to be quoted. Use branch thunks and the displayed literal constructor for the next stage, reducing the successor numeral inside it. Each stage on failure therefore reduces to the next literal stage. It has just one redex W W. Its first step is a full development, so the same triangle argument makes these stages cofinal. They are applications, hence no abstraction reduct is possible. This proves (1) with cofinal bound one.

## 4. Powers and systems

If H has two indicated periodic values, take a common positive period r. Apply (1) to Hʳ. Every open compositional root of a power of a zero is itself an open power. Indeed suppose Hʳ z = Zᵐ z. The open H z has no abstraction reduct, since substitution of Hʳ⁻¹ z would preserve it. In Hʳ⁻¹(H z) mark the innermost H z. It is open only in the fresh z, so moving it under fresh binders causes no capture and the same tracking works. In a join with Zᵐ z the sole z has to come from such a mark. Every reduct of Zᵐ z is a spine of m reducts of Z ending in that variable. The surviving mark must be a whole suffix, showing H z = Zˡ z for some 0 ≤ l ≤ m. In fact r l = m by cancellation and rigidity of z. This includes m = 0. All J-values are fixed, including a closed injection of the β-quotient, on which any computable classifier on H-fixed inputs is constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

For the simultaneous statement consider n equations

    xᵢ = Hᵢ x₁ … xₙ              (1 ≤ i ≤ n).

Suppose two solutions belong to J(S)ⁿ. For each coordinate where they differ, (1) makes the right side an open power applied to a single input coordinate. That input must also differ between the solutions. Thus we can put the same arbitrary J t in every differing coordinate. All these equations will hold regardless of how the other coordinates are filled. Solve the remaining equations by a fixed point on a Church tuple of those coordinates, taking the projections of the result. If there are none, the assignment already suffices. For distinct solutions this gives a closed injection of all classes into the solution tuples, since one differing coordinate recovers J t. Marking **all** coordinates in §2 is necessary here. Equal coordinates at the original two solutions may change when solving the remaining system.

## 5. Three boundary checks

**Arbitrary width.** Even when the P's in (3) depend on the variable, in the unary case H still has infinitely many fixed classes. For h = 0 use identity. Otherwise write B(x) for (3) and put

    V = λv w.B(v v w)           X(t) = V V (Ω t),        Ω = (λs.s s)(λs.s s).

Every X(t) unfolds to B(X(t)). It is a zero. Otherwise deterministic weak-head reduction would have to reach a binder in P₁(X(t)) after the two initial contractions. Before inspecting X(t) the same steps work with a fresh variable instead. No binder can be reached without inspecting X(t), since P₁ takes zeros to zeros. Reaching X(t) in head position would require a strictly shorter weak-head computation to a binder in X(t) itself. This contradicts [weak-head factorization](../formal/FrontierResearch/WeakHead.lean#L284). Thus all the P's on X(t) are zeros. In a smallest common reduct for X(t),X(u), pending stops retain the final Ω-tag and have operators reaching a binder. Exposed stops have zero operator. Two pending stops recover t = u by cancellation. Two exposed stops give a strictly smaller common reduct by peeling h layers. Hence the map is injective.

One cannot always replace (3) by (1) for a given wide Z. Take the universal tester value k from the [single-block construction](joint-images.md#2-one-exceptional-equivalence-class) (apply its classifier to a pair of identities, with agreement of the two projections as the block) and Z = Ω k. Choose Q with Q t = k exactly on J I and J K, where K = λx y.x. Then H t = Ω (Q t) t fixes both. It differs from every power at Ω because Ω is not Z-fixed, so Q Ω ≠ k, and the rigid application spines separate the results. No V can recover I,K respectively on these two zeros. Projecting a normalization to I would erase every mark, giving I at both. Thus the spine alternative is needed.

**The same stream injection cannot protect every pair.** For *any* zero Z the map H = J itself has a closed injection of fixed values. Use X(t) as above with B(x) the inline Rₓ(C(x)). An outer pending stop has last argument a reduct of Ω t and operator reaching a binder. In an exposed R term the operator at a peeled Z layer is a zero, while the pending R application has last argument reaching a binder. Thus outer pending can meet only outer pending. If both terms expose R, peel matching Z layers until two pending R applications meet. After one or more layers their stream arguments are pairs whose first components give a smaller join of X(t),X(u). At depth zero compare C(X(t)) and C(X(u)). Their common reduct still carries a reduct of the starting argument in the last operand at either pending stop or in the first component of the pair. These positions are again strictly smaller, proving injectivity by descent. Since Z(J z) = J z, an open J z = Zᵐ z would imply Z z = z by cancellation, impossible. Take a,b to be two different such X values. Then J fixes J a,J b without being a power.

**No transfer by coding alone.** An exhaustive pair of arbitrary solutions, if one exists, can therefore be recoded as a pair for which even a single operator fixing both necessarily fixes infinitely many. Applying this to selected classes in [a union of components](marked-answers.md#3-uniform-failure-even-with-a-parameter-and-count-two-guaranteed) requires choosing the protected digits before constructing Z. The result does not preclude a different representation, or a system with extra unknowns outside the encoded family. Can an operator fixing two arbitrary zero solutions force a common extraction as in §2 without first changing their representatives to a new coding?
