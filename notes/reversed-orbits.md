# A fixed-point set on which another operation has no periodic point

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720604068) · [Amplification](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720703343) · [Words](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720764184) · [Exceptions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720912359) · [Review](../reviews/reversed-orbits.md)

Fix an integer d ≥ 2. Work in pure λβ. Composition is written by juxtaposition of map letters, with the rightmost acting first. Powers mean iteration, including the empty word for the identity. Points are closed and may diverge. Here are two ordinary results.

* For **any zero** A (no abstraction reduct), a closed injection R satisfies A R Aᵈ = R, even at a free argument. Thus R preserves every set of points fixed by a positive power of A. Yet it acts there **without any periodic point**.
* Given **any c.e. β-saturated set P** of closed terms, there are closed maps A,R with the same open law whose common periodic classes correspond bijectively to P modulo β. Each common periodic point is fixed by both. For example take the two classes of I and K to obtain exactly two common fixed classes, both nonnormal. Even though R preserves S(A), no further periodic classes of R occur in S(A).

In both examples every single word has countably infinitely many fixed classes. Section 5 classifies arbitrary families of words. In particular no composition solves the [original problem](../research/problem.md). The new requirement compared with [two images](two-images.md) and [joint images](joint-images.md) is an open relation between the maps. In the second example the two images intersect even over parameters with **no** common periodic class.

## 1. The comparison that grows

First work with a single row of maps A,R. For a natural k write u ≼ₖ v if u and v reduce to a common term in at most k parallel rounds **from u**. The other path is unrestricted. Each round contracts any selection of existing redexes, innermost first. Idle rounds are allowed. Costs add under composition of comparisons by [parallel diamond](inner-delay.md#1-the-test). A context preserves the comparison at the same cost.

We use literal expressions for A(t), R(t), each an application or the specified result of substituting into a template. In §§2–3 the following rules hold even with smaller joins where indicated. A smaller join has fewer syntax nodes at the common endpoint and the same upper bound on the first path.

1. A(u) ≼ₖ A(v) implies u ≼ₖ v with a smaller join. Likewise for R.
2. In a comparison of R(u) with A(v) in either orientation, one may replace R(u) by A(R(Aᵈ(u))) while retaining the endpoint and the budget.
3. R(u) ≼ₖ Aᵖ(v) implies p ≤ k.

They imply injectivity. They also give the following cancellation of a difference of p layers, preserving **the original k**.

    R(u) ≼ₖ Aᵖ(R(v))   implies   Aᵈᵖ(u) ≼ₖ v
    Aᵖ(R(u)) ≼ₖ R(v)   implies   u ≼ₖ Aᵈᵖ(v).

Here Aᵈᵖ means the product exponent d·p. Use rule 2 and cancel A, p times, then cancel R.

**Amplification.** If W is any word containing R, no point has both a positive A-period and a positive W-period. Indeed suppose Aᵖ(x) = x and Wʳ(x) = x for p,r positive. For n a positive multiple of r there is a comparison

    Wⁿ(x) ≼ₖ Aᵖ(Wⁿ(x))                  with k ≤ C(1+n)

for a constant C. Use n/r copies of a fixed comparison of Wʳ(x) with x in successively shorter contexts, then a comparison of x with Aᵖ(x), then the reverse comparisons in the extra context Aᵖ. Choose the two finite witnesses for the two directions separately.

Cancel like A prefixes. At each R move the difference to the inside by the displayed rule. It changes sides and its magnitude multiplies by d. At the jth R, counted from one, for odd j the left starts with R and the right has at least p·d^(j−1) explicit A's. Rule 3 forces k ≥ p·d^(j−1). The largest odd j grows linearly with n, a contradiction. There is no subtraction from a budget passed to the next state.

## 2. A zero on the outside

Put

    D = λu s.A (u u (Aᵈ s))       R(y) = D D y.

The two head steps give A(R(Aᵈ(y))). A and R have no abstraction reduct when applied to any argument. In a reduct of R(y) before consuming y, the operator can still reach a binder and the last argument descends from y. After consumption the operator is a reduct of A and cannot reach a binder. Thus a match with A(v) forces both head steps.

Use the following elementary fact. When a displayed redex is eventually contracted at its position, with no contraction above it beforehand or in that same round, one may perform that contraction first while keeping the endpoint and the upper bound on rounds. In all the earlier rounds and the firing round, replay the reductions of its body and argument by parallel substitution in the contractum. Other positions remain independent. First do this for D D under the final application. Its contraction cannot already consume the state in that round. Then do it for the pending binder at the root. This proves rule 2 without moving any subsequent head steps of A.

Matching two A applications gives immediate descent to the operands. In a comparison of two R calls, either both operands are pending, giving the smaller join of states, or both are exposed. In the latter case strip the A's and apply the claim for R at the smaller join. Then cancel d applications of A. This proves rule 1 by induction.

For the layer bound keep the following description of one call. Use a letter a for any reduct of A. Ignore reductions inside such letters. Begin from (D′ D″) t, with each half independently reduced from D. A contraction of the two halves makes a pending row (λs.a U) t with U another call at aᵈ s, using the second half twice. A pending row may be consumed to give a U[s:=t]. Allow reductions recursively in U, both before and after consumption. Every state position occurs once. Its surroundings are applications of zero letters, and the state itself is never used as operator. Thus substitution there preserves the description. The total number of pending and exposed rows in this calculation rises by at most one in each parallel round. Only the terminal pair of halves creates a row. All previously pending contractions merely turn rows into exposed ones. Steps in the independent letters and the state cannot change this count. Consequently there are at most k exposed rows. A match with Aᵖ(v) requires at least p of them, since a pending operator reaches a binder. This proves rule 3.

## 3. A row with controlled exceptions

Let P be as in the introduction, possibly empty. Set I = λx.x, K = λx y.x, Ω = (λx.x x)(λx.x x), and ⟨x,y⟩ = λk.k x y using a fresh k. Use a [C021](../research/claims/C021.md) list for a single block consisting of Ω and all ⟨c,y⟩ with c in P and y arbitrary, up to β. For example use Scott indices, print Ω at zero, print an accepted pair on finite certificate success and Ω otherwise, and take every partner index to zero. This is the [one-block construction](joint-images.md#2-one-exceptional-equivalence-class). Thus **every** literal end lies in the block. A pair with first coordinate outside P cannot equal any end by projection and the absence of a binder at Ω.

We need a syntax in which the recursion has a forced first step even when the list programs themselves contain redexes. Here are all details of that change to [A047 §2](../research/approaches/A047.md#2-follow-one-input-of-a-list-classifier).

### Program

Use a fresh variable q. For each of the four data terms E,s,b,t₀ (enumerator, successor, partner, start) recursively replace every application M N by q M′ N′, using the translated subterms. Prefix the whole result by q too. Use the resulting symbols Ē, ŝ, b̂, t̂₀. These are normal, remain normal when applied to normal arguments, and specialize at I to the required data up to β. The following terms are inside a binder on a. All local binders are fresh.

    δ = λx y.y (q x x y)              Θ = q δ δ
    U = λf g x y z.f x (a (Ē x)) (f (ŝ x) y (g (ŝ x)) z)
    B = λf g x.f (ŝ x) (a (Ē (b̂ x))) (g (ŝ x)) (g x)
    J(w) = Θ (λv.q U v w)             G = Θ (λu.q B (J(u)) u)
    F = J(G)                          L_q(t) = λa.F t̂₀ (a t) (G t̂₀)
    A_{q,c}(y) = L_q(⟨c,y⟩).

J(w) and A here mean literal insertion. With q,c free, A_{q,c}(y) is normal for normal y. Put A_c = A_{I,c}. These are the original outputs modulo β, by reducing the gates even under the binders. In particular the kernel conclusion of C021 applies.

**Comparison in the new syntax.** For q = I use the displayed data literally, with tᵢ₊₁ = ŝ tᵢ. An L_I(t) comparison with L_I(u) gives a strictly smaller join of t with u or a literal end at no greater cost on the left. To check this, Θ h now takes three head steps to h (Θ h), with the same Θ. Then F takes five to U F G and G takes five to B F G. A stage F tᵢ (a t) T takes ten steps to

    F tᵢ (a (Ē tᵢ)) (F tᵢ₊₁ (a t) (G tᵢ₊₁) T).

Through stop eight the last arguments are a t and T. At stop nine the last argument T is pending on the abstraction with the displayed result as body and a variable in place of that T. The tail G tᵢ takes eight steps to

    F tᵢ₊₁ (a (Ē (b̂ tᵢ))) (G tᵢ₊₁) (G tᵢ).

Before that expansion its operator can reach a binder. The first item of an expanded tail cannot do so, since the stage computation with its last argument in place continues indefinitely. These are exactly the head alternatives of the [stage and tail induction](fixed-traces.md#2-two-positions-inside-one-output). At each complete stage move the distinguished payload to the first item of the tail. At a partial stage follow the visible argument, the smaller pending body or the tail carrying the selection. At a nonempty tail descend to the selected item or the remainder, expanding the opposite G tail first if necessary. Thus only the indicated initial input and literal ends can occur on the other side. The [restricted suffix bound](inner-delay.md#2-the-open-argument) keeps the left cost under each binder and at each selected child. This argument works on the new terms directly. It does not advance one side to the old spelling at zero cost.

### Three rules outside P

Fix a closed c outside P. Rule 1 for A_c follows from the comparison and the literal pair. The end alternative is impossible. Use

    N = λu q c s.A_{q,c}(u u q c (A_{q,c}ᵈ(s)))
    R_c(y) = N N I c y.

N is normal. Four head steps give A_c(R_c(A_cᵈ(y))), a literal abstraction. All earlier stops are applications ending in the state. A reduct that is still an application therefore has last argument reduced from the state at no greater cost. This follows by weak head factorization or directly because the last argument stays pending until the fourth contraction. For an abstraction the four head steps can be taken first without increasing the remaining budget by the argument of §2. This proves rule 2. For rule 1 on R_c, two pending states give the claim immediately. Two exposed abstractions give a smaller comparison at R_c(A_cᵈ(u)) and R_c(A_cᵈ(v)) by cancelling A_c. Apply induction on join size and cancel the d copies of A_c.

For rule 3 prove the bound uniformly for all c outside P and all left states. If p > 0 the endpoint must be an abstraction. In the first round contracting N N, and in any preceding rounds, the only other activity can be inside c or the state. Keep their current reducts c′,u′. With **at most k−1** rounds remaining, finish factoring the three remaining head steps through the first abstraction. The source of the comparison is now

    A_{c′}(R_{c′}(A_{c′}ᵈ(u′))).

Compare with A_cᵖ(v). The outer L comparison and the pair give R_{c′}(A_{c′}ᵈ(u′)) ≼ₖ₋₁ A_c^(p−1)(v). Here c′ is still outside P. For induction allow the tag on the right to be **any** closed tag, independently of the left one. The left input alone excludes all ends. Induction gives p−1 ≤ k−1. This proves the bound, including k = 0 when no exposure is possible.

The two uses of the witness must be kept separate. The estimate k−1 applies after changing the state and parameter. Rules 1 and 2 use the original state and the full k. Charging a round while restoring the original state would repeat the [delay error](regular-separation.md#why-a-delay-in-the-spelling-need-not-pay-for-the-next-comparison).

## 4. Packing the parameter

Use A and R for the closed maps sending an arbitrary input z to

    ⟨π₁z, A_{π₁z}(π₂z)⟩       and       ⟨π₁z, R_{π₁z}(π₂z)⟩,

respectively, where π₁ and π₂ are Church projections. The law A R Aᵈ = R follows at a free input from the four head steps and projection, without any row test. Thus R sends Aᵖ-fixed inputs to Aᵖ-fixed outputs by iterating A R Aᵈ = R p times.

Every point periodic under a nonempty word is a pair up to β since it belongs to that word's image. Each row preserves the first component. Outside P there is no common periodic point for A,R by §1. Inside P the A_c output is a constant on closed inputs. By unfolding, R_c has the very same value at every closed input. Call this value k. In fact it is L_I(Ω) up to β, independent of c. Hence the common periodic classes are precisely

    ⟨c,k⟩    for c in P.

Projection recovers c, including for nonnormal representatives. The infinite stage computation inside the outside binder of k rules out a normal form. Thus P consisting of the two classes of I and K gives the promised distinct nonnormal answers. In every row R_c already takes all its values in the image of A_c. Disjointness of the two images plays no role.

## 5. All finite compositions

Work in the zero example or in one row outside P. A word W has m letters R. Give it weight s by adding (−d)ʲ for each letter A with j letters R to its right. For two words the rule is

    (m,s)(n,t) = (m+n, (−d)ⁿ s + t).

At m = 0 the word is Aˢ. For m > 0 it has the same action as

    R^(m−1) Aⁱ R Aʲ            with j − d i = s,   i,j ≥ 0.               (5)

Indeed A R Aʰ R = R Aʰ R A^(d²) for any h ≥ 0. Insert R = Aᵈ R A^(d²) for the second R, commute Aʰ with Aᵈ and use A R Aᵈ = R. Push A's to the right across two R's at a time. Only the last two gaps can retain them. One can increase i by one and j by d simultaneously by the law, so any nonnegative solution works. This realizes every integer weight at positive m.

For two words with equal m but different weights s,t, equality at a point x is equivalent to A^|s−t| fixing x. At m > 0 take i common and sufficiently large in (5), then cancel the identical injective prefix. The case m = 0 is direct. In particular this equality cannot hold everywhere. One may test I in the zero case and Ω in an unaccepted row, since a positive A iterate respectively has no binder or has a binder.

Associate to (m,s) the affine map z ↦ (−d)ᵐ z + s. Products compose these maps in reverse order. Consider any family of words, ignoring empty words.

* If no R occurs, all common fixed classes are the classes fixed by A raised to the greatest common divisor of the positive lengths. With no constraints all classes qualify.
* If R occurs, the family has common fixed points exactly when all the affine maps fix a common rational number. Indeed at a common solution x the products VW and WV agree at x. They have the same R count and therefore the same weight, since x cannot be A-periodic by §1. Thus the affine maps commute. A map from a word containing R has slope of modulus greater than one. Its unique fixed number must be fixed by each commuting map. In particular a positive pure A power is excluded.
* Conversely let the common number be h. Then s = h(1−(−d)ᵐ). The positive m making this expression integral are exactly the multiples of a least one l. In lowest terms the denominator divides 1−(−d)ᵐ for at least one m, hence is coprime to d. Take the multiplicative order of −d modulo that denominator, using l = 1 for denominator one. Choose a word U of length **in R letters** l with that weight from (5). By the multiplication rule each word acts as U^(m/l). The common solutions are exactly those fixed by U raised to the greatest common divisor of these exponents. This uses only the elementary fact that a least positive return time divides every return time. No claim of literal equality of strings is needed.

**Abundance in each compatible case.** Every nonempty word W has a closed injection of all β-classes into its fixed set. Let

    C = λu t.W(u u t)         Y(t) = C C t.

Use T(z) = λw.z as tag in the zero example and T(z) = Ω z in an unaccepted row. Y(T(z)) unfolds to W(Y(T(z))). In the zero case every nonempty word sends every argument to a zero. In an unaccepted row every nonempty word gives an abstraction reduct. The tags have the opposite behavior and recover z by stripping a binder or cancelling Ω.

In a smallest join of Y terms for two unequal tags, both pending last arguments would equate the tags. A pending Y cannot match the unfolded word. For the zero example an exposed A has a zero operator and a pending Y has an operator reaching a binder. For a word starting with R, a pending R has a last argument that is a zero, being the remaining word on Y or Y itself. For an unaccepted row an exposed A is an abstraction and a pending R has an argument reaching a binder. In both settings the pending R operand thus differs from the tag. Use exact head factorization up to consumption of the corresponding last argument in each case. If both Y terms have unfolded, rule 1 applied to the letters in turn gives a smaller join of the Y terms, impossible.

For the packed operators the same arithmetic works simultaneously in every unaccepted row. Every accepted row contributes its one solution for any nonempty family of nonempty words. Thus incompatible words have precisely the answers of §4. Compatible families have infinitely many common fixed classes, either by the injection in one unaccepted row or by projection if all rows are accepted. This includes every single word. Countability follows from finite syntax.

## 6. Why the argument stops at two equations

A return time in S(A) for R is automatic on a nonempty finite S(A), since R acts on that set. For an arbitrary closed F the normal controller can be replaced by λu s.F (u u (Fᵈ s)), so the same open law always exists. The three comparison rules are additional information. For example at F = λx.I the two equations have the common solution I. Take F = I to see the need for the rule bounding layers even when the outer map is injective. At d = 1 the discrepancy alternates without increasing. The argument does not decide the [unscaled example](stream-labels.md#4-when-the-same-binder-supplies-both-operators).

For the packed example every closed map returning pairs and preserving the first projection on all pairs has a fixed pair in **every** row. Hold c fixed and take a fixed point of y ↦ π₂(H ⟨c,y⟩), where H denotes this map. More generally if the first output is h c on every pair and H returns pairs, the fixed pairs project onto exactly S(h). Selecting just two parameters that way already requires the original result for h. Can feedback from the second component change the first coordinate so that fixedness forces the two equations simultaneously, without leaving a fixed point above each rejected parameter? Neither this step nor an unrestricted exclusion is proved.
