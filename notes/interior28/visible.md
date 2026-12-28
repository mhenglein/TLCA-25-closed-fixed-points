# Two observations determine one whole program

28 December 2026 · [Question](visible-plan.md) · [Lean input](HaloFinal.md) · [Review](../../reviews/interior28/visible.md) · [Checks](visible-replay.md)

All equalities here are β on finite terms, with closed inputs unless a name is explicitly free. Use the same guarded Fᵢ as in [the literal comparison](certificates.md) with its `Supplies` hypothesis. This includes the explicit all-default examples and the implication from a certificate at each Church numeral. Change **the histories**, keeping the operators.

    S t = λh.h t,        B t = λh.h h t,          Δ = λd n.f (d d (S n)),
    R(d,k,Y) = fᵈ (Δ Δ (Sᵏ (B Y))),              A(d,k,Y) = λf.R(d,k,Y).

Here h is always fresh and d,k≥0. Call V deep at F when for every n≥0 some closed U satisfies V = Fⁿ U. The witnesses need not be coherent. Fix i≠j, a closed β-normal Y and a closed X.

**Theorem.** The two conditions

    X Fᵢ = A(d,k,Y) Fᵢ,         X Fⱼ is deep at Fⱼ                           (1)

hold together **if and only if X = A(d,k,Y)**. This identifies the program itself, even on arguments to which no test was applied. In particular every program meeting (1) lacks a normal form. It is clear in the sense of [the late observer proof](actions.md#3-freeze-an-observer-from-a-single-value). There are unboundedly many inequivalent such programs as the payload or offset varies. At the first operator equality with a second emitter, even with arbitrary closed payload V, requires k+e = l+d and Y = V for its parameters e,l,V. The converse follows by advancing both clocks to a common depth. The kernel checks necessity as `emitters`. For the ordinary extension to any normalizable Y choose its normal form and apply congruence throughout.

These are nonperiodic values under the test operators. They need not be fixed there. Section 3 applies (1) to a **different** operator H. It gives a dichotomy test for H when even one fixed program satisfies (1), and an infinitude test without a fixed program if suitable later observations advance. Neither hypothesis is automatic for a general H.

## 1. Why the extra binder works

A change of the clocks in [the previous comparison](mixed.md) was needed because its Ω stamps are dark. A naive change fails even for a closed input. Take x = Zᵢ I with Zᵢ the old guard. In `Clash`, the left input at the new binder can be compared with f h using the one-sided rule. The right of S x could thus be λh.h (f h). This is not S y for any y in the outer context. The same objection works for B. These are `turnCounterexample` and `markCounterexample` on the actual comparison relation. There is no assertion that these abstract clashes are installed equalities.

Change the forbidden family **throughout** the induction. Now a display is a term equal to R(d,k,Y) for some **closed normal** Y. Every clash having a normal term without f on the left is literal equality. Indeed a disagreement would require a free f or a redex in the rigid guard. Apply this to the whole stamp Sᵏ(B Y), including all the new binders. Apply it also to S n in the half, where n is an ordinary variable. The exceptional two-call rule cannot change the call on d d (S n), since putting Δ for d and B I for n gives a new display with closed normal input I.

The advancing rule R(d,k,Y) →* R(d+1,k+1,Y) still takes two contractions. Reductions distinguish the stamps S and B by the length of the spine headed by the fresh variable. Each can be stripped under its binder to recover the reduction of its payload. The complete development calculation gives the same cofinal displays as before. In particular any reached display with the same initial input is on the same integer offset. This is a calculation of β equality of open terms and does not rely on an infinite tree model.

At a clash with a productive right side, replay on the left until a display is reached. The two halves must be the same on the right, since corrupting either prevents the first or the second required f. The whole clock is unchanged by the preceding argument. Thus `Near.visible` gives β equality with the display itself. The first-error induction through `Earlier.both` and `everySize` applies because positive iterations still change the offset. It is essential to use the new notion of display also in `Never`. No test of arbitrary payloads under a new binder was smuggled in.

By the two distinct heads and cancellation, (1) makes X (λu.f u) productive as before. The first test now forces

    X (λu.f u) = R(d,k,Y)                                                (2)

at **free f**, by `matchAt`. The two sides of the comparison can be compared after any β changes around a single clash. No assumption of the shape of the right side is needed.

## 2. Recover the whole program

For the forward implication of the theorem we must still rule out duplicates of the program itself. Agreement on closed abstractions is insufficient in general. Use the actual partial expansion relation E from [the first observer test](LitRen2.md). It allows individual occurrences of f to be replaced by λu.f u.

* A displayed term is short. No complete λu.f u occurs in either half, and in a closed clock there is no free f at all. Hence no proper change by E can have this target. After any reduction there is a further short display by cofinality. This is `displayShort` and `shortRead`, giving X f = R(d,k,Y).
* A cofinal display does not have the form v f with f the entire final argument. At zero leading calls the final argument is a stamp with a binder. With positive leading calls it is another display with an application at the top. If X could not reach a binder, every reduct of X f would retain this final f. Confluence contradicts the preceding property. Thus X reaches an abstraction, and opening that abstraction at f and using β gives X = λf.R(d,k,Y). See `displayAway`, `readBinder` and `exactInput`.

Conversely the emitter meets (1) at all pairs. Indeed it can advance any n times, using A(d,k+n,Y) F as the nth predecessor at any F. This proves `named`. If we only know the first equality, the constant program returning A(d,k,Y) Fᵢ also satisfies it. At j its first guard has the wrong index and it is not even one step deep. This is `oneProbeInsufficient`.

There is no normal form. A normal reduct under λf would continue to a display, but every display contains the Δ Δ redex. Yet all the cofinal displays are lit. Each half is normal. Their application reaches a binder, its application to the stamp reaches a variable head, and the remaining prefix is variable headed. Thus (2) also gives the cofinal lit premise of the late observer result. The kernel checks `notNF`, `litBody`, `litStage` and `recoverVisible` separately. The last implication to clarity does not use a normal form for X.

## 3. Count implications

Here is the external dependency. By [the ordinary root-cover result](../resolution/root-cover.md) and [darkness of covering sites](actions.md#2-compare-two-late-inputs), finite fixed count for H implies `Covered H r` for some positive r. Without any such r the canonical labeled fixed point separates every closed β class. The Lean input uses an explicit cover or proves that no cover can exist under the new test. It does not import an axiom that supplies the cover.

Take any n≥r. If **one** program X = D(Hⁿ U) satisfies (1), then for every s≥n and every closed V,

    D(Hˢ V) = X = A(d,k,Y).

In fact D(Hⁿ v) has this same value for a fresh free v. Indeed `openNamed` applies the cover to the single clear result. The later case uses V′ = H^(s−n) V as the input at n. There are no requirements on the other inputs.

Consequences follow with different quantifiers.

* If H has a fixed X satisfying (1), it has either one or infinitely many fixed β classes. In the covered case every fixed point is X by `coveredPoint`. If one sufficiently late Hⁿ U itself meets (1), the covered case also forces uniqueness, whether or not that input was a fixed point. Use `single`. In particular a finite nonsingleton cannot have any of these fixed programs. The example H = λv.A(d,k,Y) has just this one fixed class by one β step. It has no normal fixed point.
* Constancy of D after Hⁿ does not imply uniqueness of H. However every fixed class has the same D value. No D can detect two classes and also meet (1) at a late time.
* At **any** index l, X Fₗ cannot be periodic. Indeed `noOrbit` excludes every open display for a periodic program. By (2) this one has a display. Thus one later equality

      (D(Hˢ V)) Fₗ = Fₗᵖ ((D(Hⁿ U)) Fₗ),     p≥1, s≥n,                   (3)

  is impossible under the cover. This uses the same D within the comparison. The index l may differ from both original indices. No second-test depth condition on the later value is needed.
* If (1) at X = D(Hⁿ U) and (3) are jointly realizable at arbitrarily large n, H has infinitely many fixed classes. Quantify first over the lower bound on n. All other data, **including D**, may depend on it. This is `Moves` and `noCover` followed by the ordinary implication above. In particular the proof needs neither a law on all inputs nor two observed positive step laws.

The [new simultaneous-evaluation construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8162854277) need not give (1) or (3) at these operators. To use this as an unconditional infinitude argument one would still have to force the observations from a second fixed class, or find a different way to rule out the remaining covered case.
