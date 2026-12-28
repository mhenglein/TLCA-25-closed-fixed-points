# A periodic row forces diagonal histories off its anchor

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8149205761) · [Plan](one-plan.md) · [Replay](row-replay.md) · [Independent checks](../../reviews/commands28/own.md)

All terms are finite, closed and considered modulo pure β. No restriction on normal forms. Let V be a closed binary program. Suppose

    D(x) = V(x,x),       R(x) = V(a,x),       D(a) = a,
    Rᵖ(b) = b,           p ≥ 1,               b ≠ a.                       (1)

The diagonal equation only needs to hold for every closed input. We can use the literal abstraction for D if none is given. The motivating case is p = 1 with a the **unique** fixed class of D. Can R nonetheless have another one? [Own row](../resolution/own-row.md) explains the difficulty of counting solutions missed by choices. The [constant-diagonal calculation](three-rows.md) does not assume just uniqueness.

Here is an unconditional boundary. If every closed input eventually reaches a under D, every periodic class of R is a. This includes unbounded and unknown hitting times. In fact (1) gives computably many mutually disjoint complete D histories avoiding the entire component of a. A [second argument](four-step.md) distinguishes arbitrary closed labels and gives a [family of retractions](row-images.md). Neither argument requires uniqueness.

## 1. A direct finite challenge

Define closed binary programs, effectively in n, by

    N₀(x,y) = y,      Nₙ₊₁(x,y) = V(Nₙ(x,x), Nₙ(x,y)).

Induction gives Nₙ(x,x) = Dⁿ x and Nₙ(a,y) = Rⁿ y. For requested depth n put m = pn and M = Nₘ, so M(a,a) = a and M(a,b) = b.

Use the Church pair with projections L and Q. Put A = ⟨a,b⟩. Following the [two-call test](Swap.md), take the following closed terms by ordinary self-application. For each w first define g_w by the first recursion and then w by the second.

    g_w(x,y) = M(M(L w, g_w(y,x)), M(L x,Q x)),
    w = ⟨g_w(w,A), g_w(A,w)⟩.

Write u = g_w(w,A), v = g_w(A,w), Wₙ = M(u,v). Unfolding once in each order gives

    u = M(M(u,v), M(u,v)) = Dᵐ Wₙ,           v = M(M(u,u),b).

If Dⁿ Wₙ = a then u = a as m ≥ n. Now v = b. Thus w = A by its **actual pair equation**. This makes the two calls equal and implies a = b. Consequently

    Dⁿ Wₙ ≠ a       for every n ≥ 0.                                      (2)

The expressions use the given data, with no negative test or need to find a hitting time. [Lean check](Rounds.md). This elementary proof is independent of the longer path argument below.

## 2. One term and then a whole stream

For one witness t, search the actual spelling of t for any finite proof Dⁿ t = a. On the first success return Wₙ. This contradicts (2). The [totalizer on closed syntax](../periodic-open.md#why-the-indices-cannot-be-chosen-effectively) makes this a closed term.

For the simultaneous version use Church numerals k̄ as tags. At stage j we produce a closed unary Tⱼ. Test these finite certificates, with natural numbers i,h,l,r and k ≠ q in the second test.

    Dˡ(Tᵢ k̄) = a,            Dˡ(Tᵢ k̄) = Dʳ(Tₕ q̄).

Schedule each proposed text after all its indicated row indices. For example encode the whole candidate with a natural number v, including indices and the β proof, and assign it to 1 + pair(v,max(i,h)) with a standard injective pairing ≥ both entries. For the first test use h = i. Decode only that candidate, rejecting noncanonical or invalid codes. On rejection use the ordinary reply

    Tⱼ = λx.D(Tⱼ₊₁ x).

On acceptance return the closed function selecting W_(j−i+l) at numeral k and a at every other numeral. Numeral equality suffices. No behavior on nonnumerals is used here.

To fix the syntax, for a proposed index e build Tⱼ(e) as the closed interpreter of the output of program e at j. In the program build these finite texts at the requested indices using e as data, and check one bounded proof on the texts. Return the syntax for either reply, embedding the literal Tⱼ₊₁(e) on an ordinary reply. The text builder makes no call to the program. Numerical self-reference supplies the required e. See also [the implementation of a permanent wait](../resolution/common-retraction.md#2-a-strict-reading-at-a-wait). Here each stage returns an answer after checking a finite certificate.

If j is the first acceptance, all earlier stages use the ordinary reply. Hence the left side in the tested equation is D^(j−i+l) W_(j−i+l). The other side is a in both cases, using q ≠ k and D(a) = a. This contradicts (2). It would suffice to schedule at j ≥ max(i,h) since zero intervening steps are permitted. Every genuine certificate would be tested, so none exists.

Define X₋ᵢ(k) = Tᵢ k̄ for i ≥ 0 and Xᵢ(k) = Dⁱ(T₀ k̄) for i > 0. These obey D(Xᵢ(k)) = Xᵢ₊₁(k) for every integer i. No two different labels can meet even after different numbers of D steps. No orbit can meet the component of a, since a is fixed. These statements are effective given a,b,V,D,p. They do not provide b or p on input V alone.

## 3. What the stream test does not decide

The [identity control](Index.md) illustrates the error in using (2) to separate **two depths on one tag**. Even the actual D = I, V(x,y) = y satisfies (1) at any distinct a,b and all its histories are constant. If D has just finitely many periodic classes, (1) forces a nonrepeating input since different tags cannot reach the same periodic class. A single fixed class allows infinitely many proper cycles. Also [invariant projections §2](../resolution/invariant-projections.md#2-a-control-with-just-one-periodic-class) exhibits abundant nonrepeating histories with only one periodic class. Neither of those possibilities can be discarded by counting the streams.

The next test is a common reading **on all closed inputs**, avoiding the use of numeral equality. [A path of four steps](four-step.md) makes that possible.
