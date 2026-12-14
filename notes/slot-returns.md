# Varying the answer on a slot

14 December 2026 · [A145](../research/approaches/A145.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7712686299) · [Proof files](../formal/FrontierResearch/SlotReturns/) · [Review](../reviews/A145.md)

## 1. Two different counts

All terms are finite, closed and untyped. Equality is β-conversion, including on terms without normal forms. Put

    I = λx.x,      eᵢ = λx.x(x(…x)) with i+1 copies of x,
    W = λu a b z.z(u u b a),      T(a,b) = W W a b,      L x = λz.z x,
    ⟨x,y⟩ = λs.s x y,            c(x,y) = C ⟨x,y⟩,
    Z(x,y) = T(c(x,y),c(y,x)),   α = c(I,I),             A = Z(I,I).

A slot is any T(a,b). L reverses it and equality of slots reflects both entries. D is the range of Z. Assume [exactness](../formal/FrontierResearch/SwapLabels.lean) at n. In the kernel of c all diagonals form one class and each (I,eᵢ), (eᵢ,I) for 1 ≤ i ≤ n forms a class. The rest are singletons modulo β in each coordinate. A **return** R maps every input into D and fixes all of D.

By [Projection](../formal/FrontierResearch/Projection.lean), if R exists then L ∘ R has exactly n+1 fixed classes, represented by Z(I,eᵢ) for 0 ≤ i ≤ n. Indeed a fixed point must be a datum by closure under L. It is then fixed by L. The two labels of a fixed datum must be equal, and the kernel gives exactly the displayed list with pairwise different labels. This uses the range assertion even at an arbitrary proposed fixed point. Existence of R for any such C at n > 0 is open.

Here we count the possible answers of **different returns** at one slot, and test the fixed classes of a new feedback operator. They are related as follows. Take any closed H, set X(q) = T(α,q) and form

    Φ_H(q) = c(H q (R X(q)), H q X(q)).

Suppose R exists and the identity operations below are available.

* If finitely many answers are possible at each X(q), every nonempty finite composition of the Φ_H has just α fixed among all closed terms. This includes every positive power. There is an injective choice of Φ_H.
* A cycle visiting any q ≠ α forces a closed family of genuine returns with infinitely many outputs at X(q). Given any countable list of universal probes as in [A141](evaluation-in-slots.md), one stable run of genuine returns then defeats every ordinary predictor on each listed sequence at **every** sampling schedule at least as late as the probe index. Each stage still gives exactly n+1 fixed classes after L.
* In contrast, even a run agreeing eventually with R on every fixed input can defeat every predictor throughout any countable list of prescribed finite windows of stages. An adaptive schedule succeeds for that run.

The last two statements concern the [A118](finite-interpolation.md) search for a representative. Neither a failure of prediction for one run nor infinitely many possible returns entails any particular fixed count for a single unrelated operator.

**Identity hypothesis.** At a chosen d ∈ D, let m_d be a closed binary operation mapping D × D to D with d a two-sided identity there. Sections 2–4 assume one at every datum. Section 5 uses only dᵢ = Z(A,eᵢ) for all natural i. No common program taking d as an argument is assumed. For n = 1 and an ordinary return, [A062 §7](open-labels.md#7-consequences-and-controls) gives these identities by an ordinary proof, also explained in [A118 §5](finite-interpolation.md#5-open-equations-with-only-finite-tests). Use the two readers from the return and two copies of a raw name of d. Changing either group of the open diagram, with the other at d, recovers the return on slots. Composing with the return gives both unit laws on D. The Lean results keep [the units](../formal/FrontierResearch/SlotReturns/Units.lean) explicit. All assertions for general n below have that scope.

## 2. Agreement on the data

Call X **quiet** if every closed family t ↦ F t of genuine returns is constant at X. The parameter runs over all closed terms. Finitely many possible return values at X suffice by the range theorem. [Fiber](../formal/FrontierResearch/SlotReturns/Fiber.lean) proves this directly. If two values differ, for each possible output y the positive test F t X = y misses a whole class of parameters. A [universal sequence](../formal/FrontierResearch/ZeroReturn/Sequence.lean) eventually avoids each such test, impossible with a finite cover.

Take X quiet and d = R X. Suppose f,g agree on D and J sends D into D with J A = d. Then

    J Z(f X,g X) = d.                                                    (1)

Indeed vary the closed parameter t in

    Y ↦ m_d(R Y, J Z(t(f Y), t(g Y))).

Every such map is a return. At any datum the second argument is d. A constant t recovers R everywhere. Take t = I at X and use the other unit law. [Perturb.agreement](../formal/FrontierResearch/SlotReturns/Perturb.lean) works with functions built by closed terms. Its Maps hypothesis expresses closure under substitution into programs, which holds for application of any fixed closed term.

For example let d = Z(a,b), f Y = t Y, g Y = t(R Y). Any closed k with k A = a satisfies k Z(f X,g X) = a. Use J z = Z(k z,b) and cancel the common second coordinate. The analogous result holds for b. Cancellation is valid even at the exceptional pairs by [Reset](../formal/FrontierResearch/SlotReturns/Reset.lean). Thus if d equals A, Z(A,b) or Z(a,A), then X = d. Take t and k to be identities and use Z(X,d) = A iff X = d. For d = A use J itself equal to the identity.

**Selector lemma.** For quiet X = X(q), if f and g agree on D then

    q = c(g X,f X)    implies    q = α.                                  (2)

Put E = Z(f X,g X). The first reader U of a return satisfies U Z(a,b) = c(a,b) by [Projection.necessary](../formal/FrontierResearch/Projection.lean). Put h Y = T(U Y,q). Then h A = X and h E = E by the hypothesis on q. Take J = R ∘ h in (1). This gives E = R X, since E ∈ D. Now J Y = Z(f(h Y),g(h Y)) also has J A = R X. It takes E to A because f and g agree on E. Thus E = A and X = h A = h E = E. Slot recovery gives q = α. See [Selector.selector](../formal/FrontierResearch/SlotReturns/Selector.lean). Both uses of (1) are at the same quiet slot. The two maps J can differ.

## 3. Cycles and a tree of slots

Apply (2) to f Y = H q Y and g Y = H q (R Y). This gives the necessary condition for Φ_H(q) = q. Conversely X(α) = A, so Φ_H(α) = α without quietness. For a longer word start with the same f,g and let z(Y) = c(g Y,f Y). It equals α on D. To add the next letter K take

    f′ Y = K z(Y) X(z(Y)),       g′ Y = K z(Y) (R X(z(Y))).

These maps agree on D since X(α) is a datum. At X(q) their reversed label is the new composite value. This proves the assertion for nonempty words by induction. A cycle can be started at any visited member. [Cycles.closedIff](../formal/FrontierResearch/SlotReturns/Cycles.lean) needs quietness only at the starting X(q). The empty word would give the identity and is excluded.

Take H q Y = ⟨q,Y⟩. This makes Φ_H injective even without quietness. Indeed X(q) ∈ D iff q = α, by the first field and preservation of label equality by reversal. The displayed raw pair is diagonal exactly then. In any other equality of answers the raw pairs match directly or in reverse order. Both boxed entries carry q, so projection recovers equality of the inputs. See [Cancel.injective](../formal/FrontierResearch/SlotReturns/Cancel.lean). Injectivity alone is compatible with one periodic class by [C010](../research/claims/C010.md).

There is also a test using a single return edge. For any natural i set

    Bᵢ x = X(c(⟨eᵢ,x⟩, ⟨eᵢ,R x⟩)).

This sends D to A and its complement into the complement. If x is outside D, equality Bᵢ x = Bⱼ y implies i = j and x = y. The diagonal is impossible, and a reversed comparison would put x = R y in D. If **any** closed P sending D into D satisfies P(Bᵢ x) = x for this x, then Bᵢ x cannot be quiet. In fact, at that slot take

    g Y = ⟨eᵢ,P Y⟩,       f Y = ⟨eᵢ,R(P Y)⟩.

These agree on D. Equation (2) would give Bᵢ x = A.

Consequently if all the slots Bᵢ x are quiet, every P ∘ Bᵢ as above has exactly P A as its sole periodic class. For a return at exponent k+1 use (P ∘ Bᵢ)ᵏ ∘ P as the proposed reverse map. The starting point must belong to D, where P ∘ Bᵢ is constant at P A. This is [Branches.periods](../formal/FrontierResearch/SlotReturns/Branches.lean). As an ordinary consequence, from any root outside D the words in the Bᵢ form a countably branching tree of distinct classes. Cancel equal outer letters. A mismatch is impossible, and a nonempty remaining word cannot fix a point outside D. No closed map preserving D can take a proper descendant back to an ancestor, since this would reverse the first edge by composing with the rest of the path. Roots exist even among slots by [Return.outside](../formal/FrontierResearch/SlotEvaluation/Return.lean).

## 4. Varying genuine returns

Let w be universal in the sense of [ZeroReturn.Sequence](../formal/FrontierResearch/ZeroReturn/Sequence.lean). Use probes Xᵢ = T(π₁ wᵢ,π₂ wᵢ), where the π's are Church projections. We use only the fact that w eventually avoids every computably enumerable test missing a whole β-class. If two fixed closed maps differ at one slot, they disagree at Xᵢ for all sufficiently large i. Equality of their actions on a probe is such a test on w, since pairing the two entries of the missed slot gives a whole missed class. See [Avoid.loses](../formal/FrontierResearch/SlotReturns/Avoid.lean).

Suppose a slot S is not quiet. Choose a family F of returns and parameters a,b with F a S ≠ F b S. For each of a prescribed countable list of universal probe sequences Xⱼᵢ, the outputs of F a and F b therefore differ eventually. At any fixed input X where they differ, for any closed H, the following test misses a whole parameter class.

    F t X = L(H X).                                                       (3)

It is necessary for L(F t X) = H X, by involution on D. Use another universal sequence as a source of parameters. At stage m choose a parameter at least m positions along it, avoiding (3) at all Xⱼᵢ where the two maps differ, for j,i ≤ m and the first m+1 predictors in an enumeration covering closed terms up to β. This is possible by taking a common bound on finitely many proper tests. The proof uses classical choice, without deciding inequality.

Pass to a subsequence indexed by t(m) ≥ m that stabilizes each computably enumerable question about the written maps, as in [A118](finite-interpolation.md). Write Qₘ for the resulting genuine returns. Then

* For each fixed H, eventually L(Qₘ S) ≠ H S by the same proper test at S and the increasing lower bound on the source indices.
* For every j and H, for all sufficiently large i, **every** m ≥ i satisfies L(Qₘ Xⱼᵢ) ≠ H Xⱼᵢ. The test at i was already required when choosing the parameter for index t(m).

Thus no H represents this run on ordinary inputs, and even schedules chosen afterwards cannot predict infinitely often on the prescribed probes. Every L ∘ Qₘ still has exactly n+1 fixed classes on all closed terms. See [Scatter](../formal/FrontierResearch/SlotReturns/Scatter.lean) and [Cycles.anyCycle](../formal/FrontierResearch/SlotReturns/Cycles.lean). A single Qₘ repeated forever gives a different, representable run.

**Finiteness of actions.** A weaker test needs no parameterized family. A finite list covers the slot actions of all returns iff for one fixed universal probe sequence, every stable sequence of genuine returns admits some H predicting L(Qᵢ Xᵢ) infinitely often. The statement allows no returns. It is equivalent to covering the reversed actions since L is involutive on D. A finite cover gives the result by repetition. Otherwise, for each m pick a return whose reversed action differs on slots from each of the first m+1 programs. Stabilize and slow as in §5. See [Genuine.iffFew](../formal/FrontierResearch/SlotReturns/Genuine.lean). Infinitely many actions need not a priori vary at one fixed slot.

## 5. Prediction within prescribed windows

Fix countably many universal sequences Xⱼᵢ and arbitrary bounds bⱼ(i). Only the intervals i ≤ m ≤ bⱼ(i) matter. Empty windows are harmless. Assume an ordinary R and the row units of §1. We construct a stable run Qₘ with all of the following properties.

1. Each Qₘ sends every closed input into D and fails to fix some datum.
2. For every closed t, eventually Qₘ agrees with R at t Qₘ, fixes P(t Qₘ) and fixes L(Qₘ(t Qₘ)), where P w = Z(π₁ w,π₂ w). These are the required A118 tests with an additional agreement.
3. For each j,H, for all sufficiently large i and every m in its window, L(Qₘ Xⱼᵢ) ≠ H Xⱼᵢ.

Taking t constant in (2) gives eventual agreement at every fixed input. Thus L ∘ R represents the run and one can wait long enough for every sample separately to predict it correctly. This waiting schedule need not lie in a prescribed window. Taking the same probe sequence throughout and listing all total computable upper bounds, without requiring an effective listing, rules out every computable schedule s with s(i) ≥ i. See [Limit](../formal/FrontierResearch/SlotReturns/Limit.lean).

### Protect a finite list

For a finite list of t, prescribe that Q agree with R at the following list E(Q).

    t Q,    P(t Q),    L(R(t Q))     for each listed t.

Agreement at the first input makes the third the required reversed answer. Put k = length(E) + 1 and take the distinct dᵢ = Z(A,eᵢ) for 0 ≤ i < k. Distinctness uses cancellation with a common first coordinate. We need a test depending on a free closed tag z and returning A on exactly a finite set of inputs. Its construction is equational.

Start with the unequal pair I,e₁. Given the pair a,b so far and a new comparison X = Y, replace the pair by

    c(⟨X,a⟩,⟨X,b⟩),      c(⟨Y,a⟩,⟨Y,b⟩).

The new entries are equal iff X = Y or a = b. If a ≠ b, even the transposed case forces X = Y by first projection. For index i run through the comparisons of X with every member of E(Q) and every dⱼ with j ≠ i in the list of k rows. For the final pair a,b let

    gᵢ(X) = Z(⟨z,a⟩,⟨z,b⟩).

This equals A iff some comparison holds. Otherwise equality with any other such output forces equal tags, even if its pair is different. Use [Reset](../formal/FrontierResearch/SlotReturns/Reset.lean) and [Mask](../formal/FrontierResearch/SlotReturns/Mask.lean).

Start at R X. For i in increasing order replace the current value y by

    m_{dᵢ}(y, Z(gᵢ(X),eᵢ)).

The entire expression is built by application, closed terms and Church pairs from Q and X. Use a fixed point for Q as in [Program.tie](../formal/FrontierResearch/SlotReturns/Program.lean). There is no branch on β-equality. Every intermediate value lies in D. At protected inputs every step uses the right identity. At dᵢ only step i can change the result, and its left input is dᵢ, so the output is exactly Z(gᵢ(dᵢ),eᵢ).

At least one row is missed by E(Q), even with the self reference. At this row Q must differ from R. If the actions of two such Q agree on the k rows, take a missed row for just the first. Cancelling the common coordinate and reading the tag gives equal tags. No simultaneous miss is necessary. This also distinguishes actions after L by involution. Hence we can avoid agreement on all slots with any prescribed finite list of predictors. See [Change](../formal/FrontierResearch/SlotReturns/Change.lean), [Rows](../formal/FrontierResearch/SlotReturns/Rows.lean) and [Demand](../formal/FrontierResearch/SlotReturns/Demand.lean).

### Choose the pace

At step m use the first m+1 closed programs, both as tests t and as predictors to avoid on slots. Pass to a stabilizing subsequence with indices at least m. Write Q′ₘ for the resulting maps. For each m there is N(m) such that at every probe index i ≥ N(m), the reversed Q′ₘ misses the first m+1 predictors at each of the first m+1 probe sequences. This is finite use of the observation in §4.

At stage n use Q′ₖ for the largest k ≤ n such that k = 0 or

    for every j ≤ k and every i < N(k),     bⱼ(i) < n.

For fixed k only finitely many bounds matter, so the chosen k tends to infinity. This preserves stability and all eventual tests. Given j and a predictor, for i sufficiently large the chosen k covers both indices and is positive for every n ≥ i. If n ≤ bⱼ(i) then i ≥ N(k), as required. [Pace](../formal/FrontierResearch/SlotReturns/Pace.lean) and [Avoid](../formal/FrontierResearch/SlotReturns/Avoid.lean) do not require monotonicity of the bounds.

### Without a known return

Assume exactness and that any return would supply the row units. Then the A118 finite tests are **equivalent** to existence of a stable A118 run with its count in the expression algebra, property (3) and the following readiness condition. For each j, eventually in i, all m ≥ i send Xⱼᵢ into D. See [Schedule.criterion](../formal/FrontierResearch/SlotReturns/Schedule.lean).

If a return exists, use the construction above. Otherwise take an A118 run from the finite tests. Pass to a subsequence with the mth term far enough to send every Xⱼᵢ with i,j ≤ m into D. If (3) fails, infinitely often a late map sends the probe into D and agrees after reversal with H there. For each fixed datum the same maps eventually fix it. [A141](evaluation-in-slots.md) now gives a return, a contradiction. Conversely any such run gives the finite tests. The count inside the expression algebra is not a count on ordinary closed terms.

## 6. Next question

A reverse edge in §3 can be weakened further. Let Y = Bᵢ x with x outside D. Is there a closed h with

    h Y = x,       h(R Y) = R x ?

In (2) use g Z = ⟨eᵢ,h Z⟩ and f Z = ⟨eᵢ,h(R Z)⟩. They agree on D and give the required label at Y. Thus for a quiet Y even these **two** equations are impossible. This is an ordinary consequence of the checked selector, without assuming h preserves D. Recovering x from the class of Y mathematically supplies no such closed h.

There is no proof here that this interpolation must succeed, that quietness holds at every slot, or that a run representing a return exists at positive n. The two cases of §1 concern the fixed classes of specific operators under explicit premises. [Q001](../research/questions/Q001.md) remains open.
