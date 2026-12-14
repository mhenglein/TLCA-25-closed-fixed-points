# Three calls force the selected data to agree

14 December 2026 · [Issue 138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7692599411) · [Lean result](../formal/FrontierResearch/RestrictedFeedback/Main.lean) · [Checks](../reviews/A103.md)

## 1. Which construction fails?

For the [literal A095 list](anchor-rows.md#2-the-ordinary-construction), **every two selected data are β-convertible**. This includes selection of every pair, where the return and reversing maps are both constant on closed inputs. For any nonempty selection the reversing map has exactly one closed fixed class. No claim of exactness is needed. The [problem for arbitrary operators](../research/problem.md) remains open.

Use finite closed terms up to β throughout. Put

    T(u,v) = W W u v,     W = λw u v z.z (w w v u),     L = λx z.z x.

Equality of two T terms implies equality in each slot, and L exchanges the two slots. See [Slots](../formal/FrontierResearch/Slots.lean). For an ordered pair p of closed terms write p* for its reverse, d(p) for its raw tag, J for the list operation, and

    c(p) = J(d(p)),        Z(p) = T(c(p),c(p*)).
    R X = T(U X,V X),      F X = L(R X).

The set S of selected pairs is closed under reversal. A term is selected if it equals some Z(p) with p in S. On these data U,V give the two indicated labels. The feature to test is the following [feedback rule](../formal/FrontierResearch/AnchorRows/Feedback.lean#L113) for closed binary H.

> If H c(p) c(p*) = Z(p) at one selected p, every closed solution of X = H (U X) (V X) is selected.

Section 2 needs just three instances. Sections 3–4 build the required test without assuming a kernel formula or any repeated printing. In particular the proof does not try to decide equality of the labels.

## 2. Forcing an exchange

Suppose a = Z(p) and b = Z(q) are different selected data. We will build a closed D with the following properties. Write D[y,x] for D y u v when x = T(u,v) is a datum. Slot recovery makes this notation unambiguous. The brackets do not denote a program projecting x.

* D[a,b] = b and D[b,a] = a.
* Among data x the only solution of D[a,x] = x is b. At parameter b it is a.
* D[x,x] ≠ x at every datum.

Let Θ be a fixed point combinator and define

    h y = Θ (λx.D y (U x) (V x)),       g x = h (R x).

Feedback for D a and D b puts h a and h b among selected data. Correctness of U,V there and the second property give h a = b and h b = a. Since R fixes both data, g exchanges them too.

For the third call take H u v = h (R (h (T(u,v)))). Its target condition holds at p. The equation for H is exactly g² x = x. In particular z = Θ g solves it. Thus z is selected and R z = z, so z = g z = h z. Unfold h z once. Correctness at z gives D[z,z] = z, impossible.

This proves more than a contradiction for A095. For **any** U,V correct on the selected data, two distinct such data force an extra solution outside the selection for one of these three calls. If either of h a, h b is already outside, use its defining call. Otherwise use the third call and z. [Lean proof](../formal/FrontierResearch/RestrictedFeedback/Main.lean#L66). None of the calls has to be reversal.

## 3. An operation on the first slot

Fix p and q. Seek a closed binary H such that

    H a b = c(p),           H b a = c(q).

Whenever x = Z(t) and y = Z(u) satisfy H x y = c(t), require all three implications

    c(u) = c(p)  ⇒  c(t) = c(q),
    c(u) = c(q)  ⇒  c(t) = c(p),
    c(u) = c(t)  ⇒  c(p) = c(q).                                      (1)

If the anchor labels agree, take H constant at that label. Otherwise use the two reader tags on a datum x,

    r(x) = ⟨x,e₁⟩,          s(x) = ⟨L x,e₂⟩,

where the angle brackets are Church pairing and e₁,e₂ are distinct normal tags. Both have an oriented link to d(t) at x = Z(t). This is exactly [forward and backward coverage](../formal/FrontierResearch/LiteralReturn/Kernel.lean#L60), using L x = Z(t*). In particular J(r(x)) = J(s(x)) = c(t). The two readers can be interchanged.

Use the [A098 notation](axis-weight.md#2-a-test-inside-the-literal-list). At level i the list has entry Pᵢ and opposite endpoint Qᵢ. An oriented link M to N at i means Pᵢ = M and Qᵢ = N. Write Iᵢ(m) = Hᵢ(m,gᵢ) for an item, so J(m) = λz.I₀(m) with the list variable z understood. The two reductions are

    Iᵢ(m) →* Hᵢ(Pᵢ,Iᵢ₊₁(m) gᵢ),        gᵢ →* Iᵢ₊₁(Qᵢ) gᵢ.

Hence Iᵢ(Pᵢ) = Iᵢ(Qᵢ), and equality of items descends to all earlier levels. Write

    Bᵢ(m,n) = Hᵢ(m,Iᵢ₊₁(n) gᵢ).

If m = Pᵢ this folds to Iᵢ(n). If Iᵢ₊₁(n) = Iᵢ₊₁(Qᵢ) it folds to Iᵢ(m). A body at level i+1 can be moved back one level by sending it to Hᵢ(Pᵢ,body gᵢ). This takes Iᵢ₊₁(m) to Iᵢ(m) up to β.

Choose one link per reader per anchor. Their four levels are distinct. Within one anchor project to the unequal tags. Across anchors a shared level would equate the raw tags and hence the labels. Rename the anchors and readers so the earliest link, at k, is r(a) to d(p). This is legitimate since the required assertions are symmetric in the anchors.

Let j be the earlier of the two b-links. At j use Bⱼ with the payloads r(x),s(y) in the order of their b-links. Move the resulting body back to level k+1 and call it N. Form

    Hₖ(r(x),N gₖ),

move this body back to level zero and abstract z. This defines H x y by finite syntax. The [compiled expression](../formal/FrontierResearch/RestrictedFeedback/Insert.lean) accepts the outer and two inner payloads as one nested pair.

At (x,y) = (a,b), the b payload folds away in the inner item. If its reader is first, use the first fold. Otherwise use the second fold, justified by the later b-link. This leaves N = Iₖ₊₁(r(a)), and r(a) = Pₖ. The first fold at k gives J(r(a)). At (b,a) the same two possibilities for the b payload leave N = Iₖ₊₁(s(a)). The other a-link is later than k, so N = Iₖ₊₁(Qₖ). Now the second fold gives J(r(b)). This also covers j = k+1.

## 4. Why there is no diagonal

For a reference label l, put w(m) = 1 when J(m) = l and 0 otherwise. This is an integer in the proof. Give a stage its payload weight plus its tail score. A final gᵢ contributes zero. A child stage in a level i tail contributes its own score minus w(Pᵢ), added to the rest of the tail. This is the [nested score](../formal/FrontierResearch/AxisWeight/Nested.lean), which agrees across β-joins by confluence and the stage analysis including pending binders. Each intervening move to an earlier level adds zero.

Write [v] for the indicator that c(v) = l. In the unequal-label construction the score of H x y is

    [t] + ([t] + [u] − [q]) − [p].

If the result equals c(t), cancel the first [t]. Thus [t]+[u] = [p]+[q]. At reference c(q) or c(p) this proves the first two implications of (1). If c(t) = c(u) while c(p) ≠ c(q), the left side is even and the right side is one at reference c(p). This proves the third. [Lean calculation and all link orders](../formal/FrontierResearch/RestrictedFeedback/Column.lean).

Choose K by the very same construction at p*,q*. Put

    D y u v = T(H (T(u,v)) y, K (L (T(u,v))) (L y)).

The two choices of order can be independent. The two forward equations follow slot by slot. Conversely apply slot recovery and (1) separately. In the diagonal case both pairs of labels would agree, so a = b. This proves precisely the [three properties of D](../formal/FrontierResearch/RestrictedFeedback/Test.lean).

## 5. Consequences and the reduced search

In [A095](../research/approaches/A095.md), the feedback rule comes from the least index for a solution. By §2 all selected data coincide. If S is nonempty, reversal preserves its unique datum d. Feedback for reversal now says every fixed class of F equals d, and d is fixed. With S full, the joint range condition puts R X in that same class at every closed X. Consequently F is also pointwise constant. The proof includes terms with no normal form. It makes no inference from closed instances to an open equation.

Every nonempty [A099](../research/approaches/A099.md) selected solution set is therefore a singleton. Neither the two strict chains from distinct selected data nor the two-solution premise of [A100](../research/approaches/A100.md) can occur for this list. The result does not apply to arbitrary realizations of [C016](../research/claims/C016.md).

A narrower search keeps the two target blocks, the earlier-index and selected-datum tests, and the links of A095. In the third test accept **only** X = F X and choose one of the two anchors. This choice always meets the reversal target condition by the basic links. As in [A095 §3](anchor-rows.md#3-why-the-computations-have-the-stated-effect), a solution at its least index must receive a selected answer, so it equals A or B, and both are fixed. But the third test need no longer catch the three calls of §2. The two conflicting certificates in [A095 §5](anchor-rows.md#5-a-smallest-incorrect-join-and-a-failed-priority-rule) already use reversal, so the same bad order still merges A and B.

The new constraint on any successful order is that it must leave an unselected solution of at least one of the displayed calls, despite catching every reversal solution. Can such an order keep A and B distinct? This last question is open.

## 6. Infinitely many auxiliary solutions if the weaker search separates

This is an ordinary consequence of the scores. Suppose the reversal-only search of §5, with just the two symmetric blocks selected, gives A ≠ B. Write α,β for their first labels. In particular they are different since both data are symmetric. The [actual kernel and idle markers](anchor-rows.md#the-actual-kernel) still apply. At an unselected input the least index cannot fire the reversal test by §5, so its answer is still a pair of unequal zeros carrying the index and the two different side tags. At a selected input the basic links at tags 3 and 4 suffice. Thus the same proof gives exactness, and U is injective on **all** closed classes. The first label U x equals α or β precisely at x = A or x = B, respectively. Indeed neither idle pair can be in either selected block, two idle pairs with the same first label must have identical index tags, and different selected answers are separated. F is injective by reversal and slot recovery. R always has values in D, the set of all data.

In the unequal-label construction of §3 replace the outer tail N gₖ by m nested applications of N to gₖ, for m ≥ 1. Both folds persist. At (a,b) each copy of N is equal to Iₖ₊₁(Pₖ) and the current payload equals Pₖ. Expand the head block m times, retaining the existing tail as the last argument at each expansion. At (b,a) each copy is Iₖ₊₁(Qₖ), so expand the final gₖ repeatedly. No new list levels have to be chosen. Do this in both slots, writing Dₘ for the modified test.

For closed x,y define

    Δₘ(x,y) = Dₘ (R y) (U x) (V x).

At opposite anchors it gives the first input. At every reference label l, its first slot has score

    (m+1)[U x = l] + m[U y = l] − m[α = l] − m[β = l].                   (2)

Each copy contributes the same inner score minus the outer entry weight by the tail rule of §4. If outputs agree, slot recovery and score agreement equate (2) at every l. The coefficient m+1 exceeds m, so taking l = U x first recovers U x and then all the remaining indicators recover U y. This proves injectivity on ordered pairs. Unless the two inputs are opposite anchors, at least one anchor label is absent. The minimum of the scores at α,β is exactly −m. Such an output is outside D since a J-output has nonnegative score. These off-data outputs for different m cannot agree.

Let hₘ y = Θ(λx.Δₘ(x,y)) and zₘ = Θ hₘ. Then zₘ = Δₘ(zₘ,zₘ) is always off D. If hₘ A or hₘ B lies off D it supplies an extra solution of the call with parameter A or B, whose selected target is the opposite anchor. Otherwise hₘ exchanges A,B. In that case zₘ solves the square of hₘ, which fixes both anchors. This square is eligible under full A095 feedback, since hₘ y depends on y through R y. More explicitly, let jₘ w = Θ(λx.Dₘ w (U x) (V x)). Then hₘ = jₘ ∘ R and the third call takes u,v to hₘ(jₘ(T(u,v))). On u = U x and v = V x this gives hₘ² x.

Thus for every m there is a solution wₘ outside D for one of three targeted calls. Each has minimum score −m in its first slot. Even the classes Fⁱ wₘ for i ≥ 0 and m ≥ 1 are all distinct. Cancel equal numbers of F applications and use that F takes values in D. None of these classes is fixed by F. The calls vary with m. This conclusion supplies no extra solution of the original reversing equation and assumes the very separation still in question.
