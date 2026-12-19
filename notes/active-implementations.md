# Changing the recursive input at every return

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7860995987) · [Active arguments](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7861131783) · [Periods](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7861191290) · [Histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7861330126) · [Checks](../reviews/active-implementations.md)

Fix a closed B in the pure untyped λ calculus. Write S(B) for its closed fixed classes modulo β and use powers for iteration, with power zero the identity. We allow divergence everywhere. An **assignment** on closed syntax here is total computable and respects β. A **choice** is an assignment v on operators for which v(G) is fixed by G for all closed G. A λ program satisfying that specification is one example.

Can changing the active recursive arguments of a self-application produce two solutions without already producing infinitely many? At finite count a single class is forced even through arbitrarily many successive changes of operator and period. For every additional periodic class at the end, we obtain simultaneously disjoint histories outside the finite list. The histories need not close. In §5 even a very simple idempotent misses an entire copy of the closed quotient when tested by all λ programs choosing periodic points. These are ordinary proofs with some [formal checks](../reviews/active-implementations.md). The original [count](../research/problem.md) is **open**.

## 1. The example giving the question

A proof of X = B X permits changes in the [matched applications and binders](proof-components.md#1-what-can-be-changed). The [different records](hidden-changes.md#3-varying-one-active-call) need not all be connected. Consider instead changing the recursion itself. For m ≥ 1 let a superscript in square brackets denote that many consecutive **arguments** of an application. Put I = λx.x. With R any closed program, write

    D = λu₁ … uₘ d.B(d (R u₁ d)^[m] d)
    L_R = λu.D u^[m] D                   T_R = λu.R u D.

With u free, L_R u = B(L_R(T_R u)). Choosing R₀ = λu d.I makes T constant. Choosing R₁ = λu d.d u^[m] d gives L = T as terms modulo β. In particular this tests the argument actually supplied to the active recursive call. Nothing requires R to be in a given implementation record.

For a choice v, the expression L_R(v(T_R)) is fixed by B at every R. If S(B) is finite, this expression has just one value. In fact **any assignment with finite range of classes is constant**. If it took two different values, fix distinct representatives of all values nonuniformly and classify a result by positive search for its unique class. Use a [waiting term](binder-return.md#a-waiting-program-with-a-specified-failure-path) returning the other input after running that total test on its own syntax. Invariance contradicts the answer. This argument needs no procedure to find the range or decide inequality on arbitrary inputs.

At R₀ the common value is

    Wₘ = Bₘ I^[m] Bₘ,                   Bₘ = λu₁ … uₘ d.B(d I^[m] d).

Indeed D reduces to Bₘ under the binders. No assertion comparing different m follows from this test.

## 2. Powers and choices on syntax

Take k,r ≥ 1 with S(Bᵏ) finite. Use assignments R ↦ L_R,T_R satisfying

    L_R z = B(L_R(T_Rʳ z))                  for all closed R,z.           (1)

Require T₀ = T_{R₀} constant with value e on closed inputs, and **term** equality L_{R₁} = T_{R₁} = H modulo β. Let c = L_{R₀} e. We have

    H x = B(H^(r+1) x),    S(H^(kr)) ⊆ S(Bᵏ),    H c = B c = c.         (2)

For any assignment u(R) with T_R^(kr) u(R) = u(R) at every R,

    L_R(T_Rʲ u(R)) = c    for every j ≥ 0,        u(R₁) = c.             (3)

If we only have T_R^(i+kr) u(R) = T_Rⁱ u(R) for **some** i ≥ 0 at each R, the first conclusion **still holds for every j**, and H u(R₁) = c. At R₁ the initial value itself is c if it is already periodic.

**Proof.** Iterating (1) gives L_R z = Bⁿ(L_R(T_R^(nr) z)). Taking n = k sends each T_R^(kr)-fixed z to S(Bᵏ). At R₁ every x fixed by H^(kr) is H of another such z, namely H^(kr−1) x. This proves the inclusion. For each j the expression in (3) is an assignment into S(Bᵏ), as rotation preserves the period. It is c at R₀, hence everywhere. At R₁ this makes every strictly positive iterate of u(R₁) equal to c. One is u(R₁) by periodicity. Take for u the ordinary self-application choice at T_R to obtain H c = c. Equation (1) now gives B c = c, also a direct consequence at R₀.

For the eventual version search for any witness and go forward to a multiple of kr at least that large. The resulting assignment respects β, even if the search returns different witnesses on equal names. Any two such multiples give equal terms by periodicity from the earlier witness. Apply the first part and rotate around the resulting cycle, including back to the first periodic position. For earlier j choose n with j+nr ≥ i. Now (1) gives L_R(T_Rʲ u(R)) = Bⁿ c = c, and in particular H u(R₁) = c. The term equality at R₁ is important when passing to an arbitrary β-invariant choice on syntax.

## 3. Repeating the change

At each stage (1) itself may be built uniformly for **all** predecessors B. Take, for example, a fixed λ fixed-point combinator Y and

    L_R = Y(λh z.B(h((R h)ʳ z)))               T_R = R L_R.

Here R₀ = λh z.I and R₁ = I work. The example of §1 also works at any B for r = 1. In these examples c is itself a choice as a function of B, since (1) at R₀ already gives B c = c independently of finiteness.

Start with B₀ = B and k₀ = k. At step i take such a uniform construction for Bᵢ with parameter rᵢ and write Bᵢ₊₁ = Hᵢ, kᵢ₊₁ = kᵢ rᵢ. By (2) the finite sets S(Bᵢ^kᵢ) are nested. **All the cᵢ agree.** Indeed use the next stage's choice at T_R in (3) at the present stage. This requires the next stage to give a choice on arbitrary predecessors, including those tested away from R₁. Having the equations just at the displayed Bᵢ would not justify it.

There is a useful check on the orientation of (1). For successive stages H,G with parameters r,s,

    H = B ∘ H^(r+1),       G = H ∘ G^(s+1)       imply       B ∘ G = G^(rs+1)

as maps on closed classes. Indeed G = Hʳ ∘ G^(rs+1) by iteration. Apply B on the left, substitute G = H ∘ G^(s+1) for the last G next to Hʳ, then cancel B ∘ H^(r+1) to H. The result is H ∘ G^(s+1) ∘ G^(rs) as claimed. In particular two changes give **forward** action on the last image. They do not prove surjectivity of that image on S(B).

## 4. If other periodic classes survive

Take X = S(H^(kr)) ∖ {c} in §2. On S(H^(kr)), H is a permutation and B acts as H to the power −r. Indeed B(H^(r+1) z) = H z and every element is such a power. Thus for x in X, H x lies on a B cycle disjoint from c.

Fix any finite list of forbidden forward B orbits, including those of S(Bᵏ). There is a computable sequence of closed zeros Qᵢ such that **simultaneously for every x in X** the histories

    a(i,x,j) = L_{Qᵢ}(T_{Qᵢ}^(rj) x),        j ≥ 0,

satisfy the following.

* B a(i,x,j+1) = a(i,x,j). No history meets even the component of a forbidden orbit. Here two points are in one component if some forward iterates, at possibly different times, agree.
* Histories at different i have disjoint components, even for different x. For the same i, distinct x give distinct values at any common j. They have disjoint components if H x and H y are on different B cycles.

Take representatives of X and the finite information about their cycles nonuniformly. Use [simultaneous waits](binder-return.md#a-waiting-program-with-a-specified-failure-path) for Qᵢ. Search for a first violation, including the offending indices, times and a β proof. By (1) component tests can be performed at j = 0. The possible replies on a hit are precisely the two probes. At R₀ the value at j = 0 is c. At R₁ it is H x.

For a forbidden orbit meeting c, prescribe R₁ to the offending wait. For one missing c, prescribe R₀. This is just one bit of fixed information per forbidden orbit. For a collision at different i, prescribe R₀ to the first and R₁ to the second. For a collision within one i use R₁. At equal j it gives H^(rj+1) x and H^(rj+1) y, distinct by the permutation. For a component test the two cycles were disjoint. In each case the certified equality contradicts the reply. Thus there is no hit and every wait is a zero. The sequence uses no oracle after the finite choices.

This gives arbitrarily many histories even from a **single** surviving x. There is no deduction that an individual history repeats. In particular, identifying its entries at j and j+k would itself contradict avoidance of S(Bᵏ).

## 5. Why a choice need not cover the fixed classes

Here is a small test at an idempotent. It is a variant of the active argument in §1 with B = I, m = 1, using literal inlining. Write

    D = λu d.d (d u d) d,         A(t) = D t D,         Z = λu.A(u),
    C(t) = (λd.d (d t d) d) D,                         d fresh.

There are exact steps A(t) → C(t) → A(A(t)). Thus Z is idempotent on closed classes and S(Z) is its whole image. It also satisfies the term equation Z = λu.Z(Z u) by reduction under the binder. The following description includes arbitrary divergent tails.

    Z x = Z y    iff    x = y   or   x = Z y   or   y = Z x.              (4)

Every reduct of A(t) is a nonempty word of A,C around a reduct of t. Each outer step is one of the two displayed and steps in the operand are internal. Complete the C layers in a common reduct to A layers. More explicitly, the two descriptions agree layer by layer until one ends. The immediate operators D t and λd.d (d t d) d distinguish A from C, and the operand is determined literally. If one description continues, completing its remaining layers gives the corresponding alternative of (4), using idempotence. The converse follows directly.

Let Ω = Δ Δ with Δ = λx.x x. Then

    J(x) = Z(Ω x)

is injective on closed β-classes. A term Ω x can never meet a nonempty word in (4). Its left child stays Ω, with head Δ, and cannot equal either immediate operator above. It cancels x by confluence. This proves injectivity.

**Missed components.** An open term p(f) with no other free variable is productive if it can reduce to n successive unary applications of f for every n. No p(Z) with p productive is equal to Z t for normal closed t or for t = Ω x with x arbitrary closed. Nor can any forward iterate of p(Z) meet the component of such a point. Prefixing p by any number of f's preserves productivity, and the target is fixed.

To prove this, group each inserted Z into one pending block. A pending block spells λu.w(u) for a nonempty word w in A,C and reads as bare f. On applying it to an argument M mark the activated block w(M), reading as f applied to the reading of M. Steps internal to the word only prolong or change its spelling. Activated blocks never supply a binder. Outside contractions replay by ordinary substitution, moving or copying whole blocks, and a contraction activating a pending block preserves the reading. Thus from any marked reduct the reading is a reduct of p(f), without η.

If p(Z) = Z t, take a common reduct and finish the indicated outer layers. The target is Aⁿ(t′) for n positive and t′ a reduct of t. Outside t′ all abstraction subterms are normal. A pending block has a nonnormal body and cannot occur there. Each activated block outside t′ occupies consecutive whole layers. Indeed the proper application prefix D v has last operand v and operator D, neither of the two immediate operators of a layer, and D itself is normal. No block can cross the Ω boundary. Hence reading gives a nonempty word of f and literal A layers on the normal t or on Ω q(f) for a reading q of the final operand. In the latter case q(Z) = x. Neither reading can give arbitrarily many f heads. Any reduct of a productive term is productive by confluence and rigidity of free f. This is a contradiction.

The [two zero tests](closed-choices.md#2-why-the-tests-can-be-repeated) now apply. Any closed λ program choosing a point of eventual positive period for every closed operator has productive open application, so misses **every** J(x), even up to orbit meeting. In §2 the assignments may be arbitrary computable maps on syntax. The present marking proof uses a λ program. The [earlier example](closed-choices.md) forces common value as well as omission at a different operator. Here (4) makes the omitted part explicit at an idempotent.

## 6. A test that does not suffice on names

Suppose Φ is a choice on syntax, or more generally selects a point of some positive period for each argument. Try to exclude Φ(Z) = Z I. With w a wait, put

    g = λx.(w I)((w K) x),             K = λx y.x,             p = Φ(g).

Search for a closed U and paths p →* E[U], p →* U. Here E is a positive number of repetitions of the two unary applications in g, using independently certified reducts of w at each occurrence. On a hit return λh.Z for w. On permanent waiting the applications of w are zeros, so the period of p at g supplies exactly these paths. Indeed join p with the explicit repeated applications to p and follow the final operand. Thus a hit must occur. At a hit g = Z and the assumption on Φ gives U = Z I.

The **two paths alone** do not contradict that last equality. Take any w reducing to λh.Z, set E to the single pair without reducing w and take

    p = E[A(I)],                    U = A³(I).

Expanding A twice gives the first path without touching w. Using the replies on the two operators gives the second. Both p and U represent Z I. This also works for every finite repetition count, expanding the old layer twice per repetition. Distinct waits with the same answer do not help this test. The example uses the actual reply on the short arm. It does not give a selector or a pair of paths known to precede the reply.

A tempting strengthening is to give the two activated layers different labelled histories, then project the long arm repeatedly across the short one. The same U in the two paths can carry **different** inherited histories. Moreover later projections can spend reductions inside the waiting operators. An unlabelled agreement at U does not justify concatenating the two histories arbitrarily often.

**Next question.** At finite S(B), does a second point have to occur in the image of a change (1) through an actual uniform periodic assignment, with a prescribed value c at the other probe? Such a transfer to the *same* two probes would settle the count by (3). Neither the existence of a second fixed point of H nor the existence of all the histories in §4 gives that transfer.
