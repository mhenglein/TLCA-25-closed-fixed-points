# One periodic tuple can conceal arbitrary dynamics

28 December 2026 · [Question and plan](suppliers-plan.md) · [Lean for the construction](Outlet4.md) · [Lean for the obstruction](Pull10.md) · [Review](../../reviews/moves28/suppliers.md) · [Replay](suppliers-replay.md)

All equalities are β on finite untyped terms. A return uses a positive iterate. A **supplier** is a closed U with prescribed values U pᵢ at the two probes p₀,p₁. Count the values modulo β, and the programs modulo β separately.

## 1. What changes if we keep every available pair?

Take [K28](../keys28/probes.md), with Kᵢ = Ω πᵢ, Church projections π₀,π₁, identity I and the usual pair ⟨x,y⟩ = λp.p x y. Keep K28's Fᵢ, H and D. The two Fᵢ are injective. For each there are infinitely many cycles of each least period. Only (D K₀,D K₁) among pairs of periodic values has a common supplier. This includes different and unknown periods. We need the following further laws for every U.

    (H U) Kᵢ = Fᵢ(U Kᵢ)
    H U = D  iff  U Kᵢ = D Kᵢ at both i
    H D = D.

The original H sends **every** supplier of this returning tuple to D. This is stronger than the two evaluation equations. Even an apparent new supplier λx.D x is equal to D here, since D is β-equal to an abstraction. [The repaired calculation](Role4.md) uses only reduction under a binder. No open η law is needed.

Now choose a single new pair of closed probes pᵢ and one other input q.

    pᵢ = ⟨Kᵢ,π₀⟩        q = ⟨I,π₁⟩
    R U = λk.U ⟨k,π₀⟩
    W(V,z) = λp.(p π₁) (V (p π₀)) z
    J z = W(D,z).

At pᵢ the value of W(V,z) is V Kᵢ. At q it is z. Conversely (R U) Kᵢ = U pᵢ. Thus **every** pair available at K₀,K₁ is available at p₀,p₁, and conversely. No periodicity is needed for this assertion. The returning pair remains unique, even though its new suppliers include a copy J of every closed β-class, with inverse given on that copy by evaluation at q.

For an arbitrary closed B put

    A_B U = W(H(R U), B(U q)).

The terms are uniform in B, using a fresh binder for U. The same Fᵢ act at pᵢ for every B. For all U and z,

    (A_B U) pᵢ = Fᵢ(U pᵢ)        (A_B U) q = B(U q)
    A_B(J z) = J(B z).

Indeed whenever U supplies the returning pair, H(R U) = D, so already A_B U = J(B(U q)). This proves the last equation and transports the entire orbit of z. All these statements are equalities of terms. The equations for whole suppliers follow by congruence in W, with no passage from pointwise tests to equality.

### Exhaustion

For every n ≥ 1 and every closed U,

    A_Bⁿ U = U  iff  U = J(U q) and Bⁿ(U q) = U q.

From left to right, evaluation makes both observations periodic. By the tuple theorem they are D Kᵢ, hence after one step U is in the image of J. All subsequent steps stay there. Evaluating at q gives the required return and identifies the argument of J. From right to left, iterate the equation at J. Equivalently A_Bⁿ(J z) = J z iff Bⁿ z = z, with the reverse implication to B obtained at q. This gives one bijection of periodic parts preserving and reflecting every return time, hence the least periods. In particular it counts **all** fixed points of A_B.

With constant B returning z, A_B U = J z iff U supplies the returning pair. For the reverse test on U take the two pᵢ evaluations of the asserted equality, use Fᵢ(D Kᵢ) = D Kᵢ and cancel Fᵢ. There is only one periodic class. With B = I the fixed classes are exactly the J z and there are countably infinitely many. Even a single choice of probes with a single choice of local actions and one returning tuple can realize whatever counts occur in the original problem. This does not exhibit any new finite size.

## 2. A zero argument cannot hide a uniformly recoverable parameter this way

A **zero** is a term with no abstraction reduct. A display is a variable, an abstraction or an application with zero operator. A term is **root-active** if it has no display reduct. Say M has a **cover in x** when a single reduct of M has every free x inside a root-active subterm, testing that subterm with its surrounding binders free. No occurrence also qualifies. This is the [earlier cover convention](../resolution/root-cover.md).

**Theorem.** For any open M and closed zeros t₁,…,tₖ,

    M t₁ … tₖ has a cover in x   iff   M has a cover in x.

The implication back to M allows the tᵢ to be open zeros, even involving x. In Lean see `peelMany` and `sameStack`. There is no bound on k. The empty list gives identity. Adding a closed argument to a covered operator gives a cover directly. Here are details for removing one argument.

### Moving a cover and reflecting substitution

A root-active term remains active under reductions and substitutions. For substitution use the deterministic weak head computation. At every reduct of an active term it can still take a step, because the term is an application whose operator has an abstraction reduct. The next step is preserved by substitution. Every finite weak head path after substitution therefore comes from such a path before substitution. At its endpoint the original application still has an operator reducing to an abstraction, so this is also true of the substituted application. A reduction below this head keeps the application and preserves access to an abstraction on the left by confluence. Weak head factorization at the given endpoint finishes the proof. Covered occurrences then stay covered through arbitrary reductions. At a contraction the substituted operand is already covered and all marked sites of the body survive as active sites under substitution, or are discarded. Hence existence of a cover respects β.

Now let ρ map variables to zeros, with ρ(x) a bare variable y. If ρ(M) has a cover in y, then M has a cover in x. Zeros may reduce, even differently on distinct copies. Use the complete development d reducing every original redex in one parallel round. The [cofinality and substitution lemmas](../../formal/FrontierResearch/Size13Audit/Cycles.lean) give

    dⁿ(ρ(M)) = ρₙ(dⁿ M),       ρₙ(z) = dⁿ(ρ(z)).

No substituted operator becomes an abstraction. Every cover can be continued to one of these endpoints. Also if ρ(M) has an abstraction reduct, then M has one. Continue that abstraction to a complete development and inspect the outer constructor. A substituted variable still cannot supply it.

Read back the marked endpoint by structural induction, lifting ρ under binders. A bare x maps to a bare y and cannot be covered there. At an unmarked application or abstraction combine the covers of the children. If ρ(N) is itself marked active, there are two cases.

* If N reduces to a variable z, then z differs from x since ρ(x) = y and the latter is a display. This reduct has no x. For example substituting Ω for a variable z in (λu.z) x gives an active expression, although before substitution the expression reduces to z. Requiring activity itself to reflect would fail.
* Otherwise N is active. Any abstraction reduct would survive. For any application reduct its substituted operator must reach an abstraction, so the operator already does by the preceding observation.

This proves the pullback. To remove an argument t from M t, first suppose M reaches λu.N. Continue to N[t/u], then apply the pullback with t for u and variables elsewhere. A cover in the body gives a cover under the abstraction. Otherwise M is a zero, so the application cannot contract at its root and no reduct can itself be active. A cover necessarily covers the left child. This proves the theorem.

## 3. What a collision excludes

Let J be closed and suppose the open term J x has no cover in x. Take **any** two inequivalent closed zeros a,b and any equal-length stacks s₁,…,sₖ and t₁,…,tₖ of closed zeros. Then

    J a s₁ … sₖ ≠ J b t₁ … tₖ.

Indeed freeze equal positions at common representatives. Place an independent fresh name at each unequal position. A collision, by [root cover §1, part 1](../resolution/root-cover.md), gives one cover including x in this open application of J x. Every appended term there is a zero, including each fresh name. The removal theorem gives the forbidden cover of J x. This uses the **ordinary** collision theorem. Lean checks the entire implication with the projection of that ordinary theorem to a single name as a premise (`Simultaneous`, `freeze`, `funnel`, `noCollision`). To apply the premise on all variables, assign a,b as dummy values on each frozen position. Pull the resulting cover back through the substitution of closed zeros at those positions. Their spelling need not be identical. A list of pairs in `funnel` permits exactly the arbitrary equal-length suffixes here. Unequal lengths do not work in general. With J = I, a = Ω and b = Ω Ω, appending Ω only to the shorter expression I a gives equality. These are distinct zeros by the rigid shape of Ω.

In particular any such collision prevents even a closed L with

    L(J Ω) = Ω,        L(J I) = I.

For a cover of J x, substituting Ω or I can only change subterms that stay dark under every substitution. The relation [Views.Agree](../../formal/FrontierResearch/DuplicationGroups/Views.lean) is preserved by L and agreement with the normal form I forces β equality. But Ω and I differ. See `visible` in [the Lean test](Pull10.md). Thus even a single original zero key cannot give one value on a uniformly decodable family J. Section 1 uses probes that are abstractions.

This does **not** show that arbitrary suppliers of the K28 tuple coincide. A family can be injective modulo β and still have no such L. The next test is to separate suppliers by a proof about their syntax while the two probe observations stay constant. The [total fixed count](../../research/problem.md) remains open.
