# Growing inputs escape all direct trials

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7794500987) · [Growth](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7794546210) · [Review and controls](../reviews/growing-inputs.md)

**The direct-only version of [Key feedback](key-feedback.md#6-the-negative-trials-and-the-two-conclusions) has countably infinitely many closed fixed classes.** One closed program injects all closed β-classes into them. This answers the coverage question even after arbitrary changes of representatives. It also rules out enlarging the accepted returns to finite cycles of forward splits with the price conditions below.

For the version accepting unrestricted negative certificates the **same program schema is constant at the default**. These are different operators. In particular an unrestricted trial paying for a merger with any of these solutions has to do something that the direct trials cannot do. This does not decide whether the protected point and the default merge in the unrestricted version. [Intrigila's question](../research/problem.md) is open.

We use [A015's increasing argument](../research/approaches/A015.md#why-literal-repetition-fails) with a divergent constructor, instead of the visible layer used there. The difficulty here is that even at a fixed point, a comparison can pass to a newly printed term instead of the old argument. To rule that out we minimize a **directed** cost to the key. The increasing argument makes no charge on that side because all the successive spellings are forward reducts. The results here are ordinary proofs on finite untyped terms under pure β.

## 1. The terms

Take the literal installations of [Key feedback §§1–2](key-feedback.md#1-the-two-lists-and-the-upper-bound).

    F z = L(z) = ⟨G[z],J[z]⟩,          B = G[Ω],          Ω = (λu.u u)(λu.u u).

The pair is λs.s G[z] J[z]. G is the five-step first list with back prints Ω up to β. All actual front prints v are linked to Ω, so G[v] = B. Let S be the fixed default. By the links in J all solutions of z = ⟨B,J[z]⟩ are equal to S, and G[S] = B. No separation hypothesis is used. Write →* for β reduction. At any closed tag t, put

    O(b) = Ω t b,                    D = λd.O(d d),           A = D D,
    A₀ = A,                          Aₖ₊₁ = O(Aₖ),
    V = λu b.L(u u (O(b))),          Xₖ = V V Aₖ.

Expand every abbreviation literally with fresh binders. The program is λt.X₀. It uses the installed terms as bodies, with no reductions required in a decoder before reaching a pair. Since A → O(A), we have

    X₀ →* Xₖ,                     Xₖ →² L(Xₖ₊₁).

Thus all Xₖ for one tag are in one fixed class X(t). Any abstraction reduct of Xₖ comes from **literal** L(Xₖ₊₁) by [exact weak-head factorization](../research/claims/C019.md). Before the second head step the last operand is intact, and any application reduct still ends in a reduct of Aₖ. Reductions under the binders of V are allowed. In particular every first field b of an abstraction reduct of any Xₖ is a reduct of G[X₀], since X₀ →* Xₖ₊₁.

## 2. Size and cancellation

**Growth.** Every reduct of Xₖ has size at least k. For an application reduct use the final operand from §1. Aₖ has k outer O frames that cannot disappear. In a frame neither Ω nor Ω t can become a binder.

For an abstraction reduct use the old box in G[Xₖ₊₁]. Under its λa there is still an a M with M a reduct of Xₖ₊₁. Indeed mark the original a Xₖ₊₁. A mark can be reduced inside its closed payload but cannot supply a binder. Replacing this input by a fresh variable z replays the exterior path. A reduct of G[z] cannot lose z, since it can be continued to the [cofinal forest waves](finite-without-return.md#cofinal-finite-forests) where the old payload still occurs. This proves persistence, including at unfinished stages. The payload M is strictly smaller than the abstraction reduct. Strong induction on size, for all k at once, gives the claim. In particular these terms have no normal form. If there were one, continue at the old box. An application normal form of a closed term is impossible, so this would give a strictly smaller normal form of another Xₖ.

**Separation outside the default.** Suppose X(t) = X(u) ≠ S. These classes are unprinted in G by §1. Of all common reducts of any Xₖ for t and any Xₗ for u take one of smallest size.

* An application gives a common reduct of the two final operands. This implies t = u. Indeed each Aₖ reduces in the original tag's family to Ω t applied to an argument. An equality of the two A terms therefore compares two such applications, where the Ω head cancels by confluence.
* An abstraction has a common first field with a marked reading of the old box on each side. Some two old marks must coincide in this very field. Otherwise the two sets of marks are disjoint, since a mark contains a closed payload and so cannot contain another box with this free a. Continue the common field to a finished forest using cofinality from the first reading. Some mark survives on each side by the fresh-variable argument. Distinct disjoint boxes can be copied or erased but no two surviving copies can merge into one, since they can only reduce inside and move as whole subterms. Each surviving mark must occupy a structural payload slot. It cannot occur inside a closed payload, and the other occurrences with head a are in normal pieces whereas the marked payload cannot normalize. Thus the forest contains at least two unprinted payloads. This contradicts the [unprinted multiset](delayed-observations.md#2-counting-paths) at the original label. Coincident marks in the initial common field now give a strictly smaller common reduct for indices k+1,l+1, also impossible.

Consequently the kernel of the program on closed classes is **exactly**

    X(t) = X(u)    iff    t = u or both are sent to S.

The class of tags sent to S is computably enumerable on names. The result so far uses no condition on the kind of negative trial.

## 3. A bounded comparison cannot recur

Fix the tag. Use d(a,b) ≤ l to mean that a reaches a reduct of b in at most l ordinary parallel rounds, with idling. Set

    h = d(B,G[X₀]),

allowing infinity. Use the [parallel rectangle](join-cost.md#1-what-changes-when-we-apply-f) and the [trial convention](key-feedback.md#4-routes-under-a-directed-bound). A split here means

    x →* T(U),

a pair with a finished installed J forest in the second field and one designated old payload U. For every other payload v require a forward exposure to a pair with first field b satisfying d(B,b) ≤ C. Each thread argument is a closed reduct of B with this same bound. No price is put on exposing T.

**Descent.** If d(x,Xₖ) ≤ l and h > C+l, then d(U,Xₖ₊₁) ≤ l.

Move the l rounds past the split. The resulting comparison from T(U) still costs at most l. Continue to l cofinal waves there. Indeed each wave extends complete parallel development, so every l-round reduct advances to this endpoint by the triangle property. At the pair develop the first field internally. In J develop the old payloads and thread arguments once per wave, complete one block per old stage and terminal, and normalize indices. Thus the resulting pair is a reduct of Xₖ with a finished J field.

Read it from L(Xₖ₊₁) using §1. The old J box from that side occupies a payload slot. Use the [six-step reading](key-feedback.md#2-making-the-keys-visible) from the installed J on that side. This reading starts at a closed payload even when we compare under fresh local names. The matched payload is a reduct of Xₖ₊₁.

* At an old auxiliary v this gives d(v,Xₖ₊₁) ≤ l. Advance v on its certified exposure. The first field b then reaches within l rounds the first field of an abstraction reduct of Xₖ₊₁. The latter field is already a reduct of G[X₀]. Hence h ≤ C+l, impossible.
* At a new print the pair has its bare first field copied from a thread. From an original thread at T to that field there are at most l rounds on the copy, **including** the work done before it became a print. By §1 this again gives h ≤ C+l.

The designated U has received just l rounds. This proves descent. In particular there is no charge for progressing the tag in the *unpriced* comparison term.

**Consequence.** Suppose there is an infinite sequence of splits

    xᵢ →* Tᵢ(Uᵢ),             Uᵢ →* xᵢ₊₁

with common C and some one spelling xᵢ recurring infinitely often. Then d(x₀,X₀) ≤ l implies h ≤ C+l. Otherwise descent followed by advancing Uᵢ gives d(xᵢ,Xᵢ) ≤ l for every i. From a recurring spelling only finitely many terms are reachable in l rounds up to bound names. These cannot include reducts of Xᵢ for unbounded i by §2. This includes finite cycles of splits and the direct return T(x) with U literally x. In a [general trial](key-feedback.md#4-routes-under-a-directed-bound) the other path goes **from x to U**. That path cannot simply be used backwards here.

## 4. Applications

**Direct negatives.** Suppose each G front which can reach a pair is printed at index j with either

* an exposure as an auxiliary of §3 at C ≤ j, or
* a finite path into a cycle of splits as in §3, starting at the printed spelling and with C ≤ j.

Here require literal forward decoding to the given spelling, as in [Key feedback §3](key-feedback.md#3-what-a-collapse-would-cost). This includes the special default, printed as a pair with first field B, and all the direct negative trials of §6 there. Invalid entries reach Ω. If charging a larger bound in the trial number, only C ≤ j is used here.

Assume X(t) = S. Then h is finite. Continue the comparison defining h to h cofinal G waves starting at B, leaving new prints raw until the next wave. The old payload from G[X₀] meets neither Ω nor a print reducing to Ω, since X₀ can reach an abstraction. It meets a front born at some wave r from 1 through h with index j ≤ r−1. In detail each wave grows the largest level by at most one from level zero, and the index used is that of the old node. The raw print has received only h−r rounds since then. Advance its decoding to the prescribed x. Put l = h−r. This gives

    d(x,X₀) ≤ l,           C+l ≤ j+l < h.

If x has a supplied exposure, the old auxiliary argument of §3 contradicts this. For a cycle use the consequence of descent. Thus X(t) differs from S for **every** t and §2 gives the injection. There are exactly countably many classes by countability of finite syntax. No application of the bounded root search for the protected gate was needed.

Further, none of these classes can have even a single representative admitting a cycle as in §3, regardless of whether it was tried. Such a representative would give a finite l while h is infinite.

**Unrestricted negatives.** Use now the full upper bound of [Key feedback §1](key-feedback.md#1-the-two-lists-and-the-upper-bound). If X(t) differs from S, then X(t) equals P and h is infinite. But the gate P reduces to L(P), which is a split with literal return at the initial J box, C = 0. This contradicts §3. So X(t) = S for every closed t. In particular a common trial mechanism sufficient for the upper bound must defeat the growth obstruction in the *actual* list used for that bound.

**Necessary cost of general trials.** The h-wave argument still produces a cheap trial x. If that trial supplies x →* T(U) and x ⇒ʳ U, the iteration with unchanged trial now gives

    d(x,Xₖ) ≤ l+kr              whenever C+l+(k−1)r < h,    k ≥ 1.

Indeed after descent prepend the r rounds to U. This explains precisely why the preceding contradiction cannot be used for an arbitrary returning path. Already X₀ reduces to a layer with selected input X₁ and X₀ → X₁ by one step in A. The increasing argument itself admits such a trial shape. No conclusion about acceptance by a particular negative test follows from this shape alone.

## 5. Arbitrarily expensive returns

For each positive integer g replace just D,A of §1 by

    D = λu₁…u_g.O(u_g I … I u_g),       A = D I … I D,

with g−1 copies of I = λv.v each time. Now A →ᵍ O(A). Nothing changes in §§1–4 except that the one-step advance of the last paragraph takes g steps. Write Xₖ as before, with g and the tag fixed.

Assume X(t) ≠ S. For every i and m we have the exact directed price

    d(Xᵢ,Xᵢ₊ₘ) = gm.

Advancing at the last operand suffices. For the reverse inequality choose a comparison with left price p < gm of smallest endpoint size over all i at this gap m. Factor each path exactly, preserving the left bound on the inner suffix by [Budget.factor](../formal/FrontierResearch/Directed/Budget.lean#L81).

* At an application the final operand gives an at-most-p-round path from Aᵢ to a reduct of Aᵢ₊ₘ. Cancel the i outer frames, restricting the rounds to their last operands. To display the next O frame from A takes at least g parallel rounds. Until all g arguments have been supplied, the operator immediately before the last argument can still reach an abstraction, unlike any reduct of Ω t. At most one of those head steps is available per round. The inert Ω, independent reductions of closed tags, and identity arguments cannot contract another spine step. The last step creates the inner seed with the same spine and with copies of D possibly carrying reduced tags. That seed cannot take its first spine step in the creating round. Repeat at the final operand to get p ≥ gm.
* At an abstraction both head prefixes end with the literal pair. Restrict to the common first field. In the left suffix a surviving old box has spent at most p rounds in its payload. Indeed in one parallel step a closed payload inside a marked box can only be passed as a whole with one internal parallel step, by induction on parallel reduction using substitution at a contracted root. Use §2 to choose coincident old boxes. Their payload gives a smaller endpoint at index i+1 with the same gap and budget, impossible.

The price has a consequence independent of the spelling used for a trial. Allow a sequence of splits xᵢ →* Tᵢ(Uᵢ) with **backward** comparisons d(xᵢ₊₁,Uᵢ) ≤ rᵢ. In particular xᵢ₊₁ can reduce to Uᵢ in rᵢ rounds. Let x₀ =β X₀. Since h = ∞ each split can use its own finite C. By descent and the triangle inequality,

    d(xₙ,Xₙ) ≤ d(x₀,X₀) + ∑_{i<n} rᵢ.

At any return xₙ literally x₀ this gives

    gn ≤ d(X₀,x₀) + d(x₀,X₀) + ∑_{i<n} rᵢ.

Repeat any finite cycle arbitrarily often. Its mean price must be at least g, attained by the single split X₀ →² L(X₁) with return price g. Thus for the direct-only operator different g give disjoint injections, and **no finite bound on mean price suffices to cover these fixed classes**, even allowing a free change of representative before choosing the cycle.

This last argument uses X(t) ≠ S in both cancellation and descent. For a modified G accepting all negative trials below some positive price, the first problem is again to establish X(t) ≠ S. The estimate at the end of §4 only runs while C plus the accumulated price is below h. It gives no contradiction by letting the number of iterations tend to infinity for finite h.

## 6. What survives a merger

Let hⱼ = d(B,G[Xⱼ]). These prices are nondecreasing since Xⱼ →* Xⱼ₊₁. They tend to infinity even if X(t) = S. Indeed a reduct of G[Xⱼ] contains a reduct of Xⱼ by §2, so any fixed number of rounds from B eventually fails. With no hypothesis of separation we still have

    d(Xᵢ,Xⱼ) ≥ min(g(j−i), hⱼ₊₂)          (i < j).

Suppose otherwise with price p and minimize the endpoint size over simultaneous forward shifts of both indices at price p. The shifted h bound still applies. Use §5 for applications. At an abstraction use J in place of G. Coincident old boxes contradict minimality as before. If disjoint, continue the left second field to its particular p waves starting at the literal J. For this continuation open the field and rename the head of the original left box alone to a fresh a′. The left parallel steps lift with this name since the box has rigid head. Apply the triangle argument with this name throughout and then restore a. Thus the left mark ends at the specified old slot. The right reading retains a mark too by §2. As in §2 both occupy structural payloads. In particular the closed thread positions cannot contain a box with the exterior free name, and the normal parts cannot hold a nonnormal payload. There is just one old slot from the left, so some new print carries a reduct of Xⱼ₊₁ from the right (writing j for its shifted index). The key of this print comes from B in at most p rounds. By §1 it is a reduct of G[Xⱼ₊₂]. This contradicts p < hⱼ₊₂.

Here is a necessary condition for a modified printer. Allow arbitrary trials with an auxiliary exposure, or with one split x →* T(U) satisfying d(x,U) ≤ r for a common integer r < g. Require C ≤ the print index as in §4. If X(t) = S then

    hⱼ − rj is bounded or has liminf −∞.

To see this, put bⱼ equal to the minimum of k+1+d(x,Xⱼ) over the front trials with decoded term x at index k, omitting invalid trials. Extraction in §4 at Xⱼ gives bⱼ ≤ hⱼ. A minimizer cannot use the auxiliary case by the first-key argument. For the split case apply §3 at Xⱼ with threshold hⱼ, then prepend the comparison to U. Hence bⱼ₊₁ ≤ bⱼ+r, so bⱼ ≤ b₀+rj. If hⱼ − rj is bounded below, let c be its integer minimum and N an index attaining it. Fix a trial minimizing b at N. Its own costs k+1+d(x,Xⱼ) stay at most c+rj ≤ hⱼ for every j ≥ N by the same induction, even without further minimization. Now

    min(gj,hⱼ₊₂) ≤ d(X₀,Xⱼ) ≤ d(X₀,x) + c+rj.

The first term on the right is a fixed finite cost because x met X at N. Since g > r this gives hⱼ₊₂ ≤ rj plus a fixed constant for all sufficiently large j, proving the dichotomy. In particular r = 0 is impossible, in agreement with §4. This argument does not rule out slow unbounded growth of hⱼ for positive r.

**Next question.** Can a genuinely installed list with the stated charge restrictions sustain this slow growth? Size alone is too crude. A large term can be prepared at little parallel cost, and the comparison on the X side is unpriced. The issue is the cost of reaching a reduct of the specified key, including any earlier work in a copy of a thread.
