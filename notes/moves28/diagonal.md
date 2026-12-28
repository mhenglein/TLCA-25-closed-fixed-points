# What a finite count would force under feedback

28 December 2026 · [Plan](feedback-plan.md) · [Lean fragment](Diag14.md) · [Replay](diagonal-replay.md) · [Review](../../reviews/moves28/diagonal.md) · [Controls and open question](diagonal-limits.md)

Use the closed family H_z, default D, anchor A, stamped literal lists L_f and probes Kᵢ = Ω πᵢ of [the preceding construction](rows.md). All terms are finite. Equality throughout is pure β, with all arguments closed unless explicitly opened. For **any** closed q choose the parameter from the candidate itself.

    B_q U = H_{q U} U = λf.Ω f (L_f(M(f,q U,U f))).

q can inspect the whole program. It need not respect the two probes. This is a new fixed-point equation. We count the closed solutions of B_q U = U.

## 1. Main implications

There is a closed map V, depending on q, taking every closed x to a fixed point of B_q. The following alternatives refer to that particular family.

* If q D ≠ A, all V x are different from D and V x I = V y I iff x = y. In particular B_q has countably infinitely many fixed classes.
* If **one** V x differs from D, a closed map j embeds all closed β-classes in the fixed set of B_q outside D. Already j x I = j y I implies x = y. Moreover for any searchable β-saturated P which the initial V x avoids, such a j can be chosen to avoid P at every input.
* In the remaining case all V x equal D. This is a necessary condition for a finite count. Then q D = A and D is fixed. Any additional solution U has the same two Kᵢ observations as D, satisfies q U ≠ A and differs at I from D and from **every** V x. No conclusion that such a U exists or is impossible is made.

More generally if q is constant up to β on the entire inverse image of the observed tuple (D K₀,D K₁), then the full count for B_q is one if q D = A and ℵ₀ otherwise. There is also a test for other state transitions in §5. The combined theorem is `W27.diagonalResult` in [Diag14](Diag14.md). Its `Result` has the conclusions for one installation and all q, with no free compiler hypothesis.

## 2. Arbitrary solutions

For every U and both i we have

    B_q U Kᵢ = Fᵢ(U Kᵢ).

Iterate this equation. By [uniqueness of the joint tuple](rows.md#3-printing-with-the-probe-free), every periodic U for B_q has the pair of observations of D. The parameter may change at each application of B_q.

We have D fixed by B_q iff q D = A. Indeed H_A D = D. If H_{q D} D = D also holds, applying I and using separation of row images gives q D = A. Conversely use congruence. For **any fixed U**, the following three properties are equivalent.

    q U = A,         U = D,         U I = D I.

The first gives U = D by uniqueness in row A. The second implies the third by application. Equality at I gives equality of the two row labels by comparing H_{q U} U and H_A D there. This is `fixedTests`. When q is constant on the inverse image of the observed pair, q D = A thus suffices for uniqueness. The opposite case follows below.

## 3. The supplier and its last operand

For a closed transition s use the following literal finite terms. Each occurrence of the list and the stamp is expanded by capture-avoiding insertion. Put

    R       = λr f w.Ω f (L_f(M(f, q (λg.r r g w), r r f (s w))))
    V_s(x)  = λf.R R f x
    V(x)    = V_I(x).

In Lean these are `staff`, `loop` and the executable closed wrapper `supplier`. The two terms inside the stamp differ. Its parameter is computed from the **present** state and its value is a call at the **next** state. In three head steps, under the displayed λf,

    V_s(x) = H_{q(V_s(x))}(V_s(s x)).

The proof uses the actual opening of λg with f as its argument, with no η-rule. For s = I every V(x) is fixed. The same holds for any s at an x satisfying s x = x.

Fix s,x and suppose q(V_s(sⁿ x)) ≠ A for every n ≥ 0. Suppose V_s(x) I = V_s(y) I. We claim sⁿ x = sⁿ y for some n ≥ 0. There is **no** condition on y in the hypothesis apart from the comparison.

Join R R I x and R R I y at an arbitrary common reduct t. By weak head factorization each arm is either pending, with the last operand still a reduct of its state, or exposed, with rigid outer Ω and a last operand which is a reduct of the literal list on the stamped recursive call. In the pending cases the operator of that last application cannot be Ω b.

* Before the first supply the operator is a reduct below the head of R R I. Equality to Ω b would require the first R to reduce to δ = λx.x x. Its second binder persists under the first binder.
* After the first supply this operator has an abstraction as its left child, whereas Ω is an application.
* After the second it is itself an abstraction. Once the last operand is supplied the exposed head is rigid.

Two pending arms give x = y immediately. A mixed comparison is impossible. When both arms are exposed, follow the old stamp of the first list in the common reduct of their last operands using [Select.look](../../formal/FrontierResearch/FixedTraces/Select.lean). A print has the reference tag at I. The first stamp has parameter q(V_s(x)) ≠ A, so only another old stamp is possible. Its last operand gives a common reduct of R R I (s x) and R R I (s y) strictly smaller than t. The hypothesis persists after the shift. Induction proves the claim. See `examinePath`, `descend` and `recoverAlong`.

For identity s the single inequality q(V(x)) ≠ A suffices, since all its iterates give x. Applying §2 now gives the exact equivalence

    V(x) I = V(y) I   iff   x = y  or  (V(x) = D and V(y) = D).

In fact the same right side characterizes V(x) = V(y), by application in one direction and congruence in the other. When q D ≠ A no fixed solution can be D, proving the first implication in §1.

## 4. One nondefault value gives a closed injection

Suppose V(t) ≠ D and ¬P(V(t)), for a searchable β-saturated predicate P. Test the following predicate on x.

    q(V(x)) = A   or   P(V(x)).

The term V(x) in this test is computed by a fixed closed supplier. Search is closed under prefixing its syntax by a fixed application and taking a union with a β-test. The resulting predicate is saturated and fails at t.

Use the [missing-class argument](../commands28/GrantEdge.md) again. For any such failing predicate S, the condition on g that S(g x) holds for some closed x is searchable. Enumerate interpreter codes and certificates, using saturation to transfer across the interpreted representative. Every g equal to λu.t fails this condition. By [the zero avoidance theorem](../../formal/FrontierResearch/ZeroReturn/Search.lean) there is a closed zero g for which **every** g x misses S. A zero has no abstraction reduct, so g x = g y implies x = y by confluence. These steps are included in `argumentSearch`, `room` and `avoidSeed`.

Use j x = V(g x). It is fixed and avoids P. Its parameter differs from A, hence it differs from D. The equivalence in §3 and zero cancellation give injectivity already after applying I. This proves `escape`. The conclusion is existence of a closed j, without any effective extraction claim from a negative premise.

Equivalently, if there are finitely many fixed classes, [Flexible.finite](../../formal/FrontierResearch/Flexible.lean) supplies a particular z at which a closed map into the fixed set can have no second value on any input. The supplier is one such map. If its common value had label different from A, §3 would identify K₀ and K₁. So this value must be D. This independent derivation is `flat`, `returnToCore` and `allCollapse`. Applying §2 to a second solution gives `exceptional`.

## 5. Which other states give solutions?

For arbitrary s and x assume only q(V_s(x)) ≠ A at the start. Then V_s(x) is fixed by B_q **if and only if** both of the following hold.

1. All q(V_s(sⁿ x)) equal q(V_s(x)) for n ≥ 0.
2. For some n ≥ 0, sⁿ x = sⁿ⁺¹ x.

Indeed, fixedness and the equation in §3 give equality at I of the row images of V_s(x) and V_s(s x) with the same nonreference parameter. Cancel at I using [the row comparison](rows.md#5-many-suppliers-with-exactly-the-same-observations). Equality of those two observed states, written using §3 again, forces equality of the next labels and equality of the next observed states. Induction gives 1 and the left-side hypothesis of §3. Apply the descent there to x and s x for 2. In reverse, the equal successive inputs give equal states, and 1 lets us transport this comparison back to the start, using the same row at each step. This proves `exactFixed`.

The parameter assumption matters. With q constantly A and s constantly b, all V_s(x) equal D. At b this follows from stationarity. Every other input maps next to b, so its state also equals H_A D = D. Thus s x = x is in general only sufficient. Even outside the reference row the proof concerns eventual stationarity with constant labels, with no finite-view assumption.

A stronger obstruction applies to any closed map k taking all inputs into the fixed set of s, with at least two distinct values. If B_q has finitely many fixed classes, **every** V_s(k x) equals D. All these states are fixed so the composite is constant by the same finite-range argument. If its label differs from A, apply §3 to two different stationary values of k. They cannot meet at any common iterate. This contradicts constancy. This is `stationaryTransfer`.

The remaining implication is [coverage or amplification of a fixed state outside these families](diagonal-limits.md). The arguments do not reduce that question to the number of row parameters or to the cardinality of an abstract set of labels.
