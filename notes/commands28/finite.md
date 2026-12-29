# Unbounded prices and finite support in one fixed class

28 December 2026 · [Plan](finite-plan.md) · [Exterior proof](front.md) · [Lean](Positive.md) · [Review](../../reviews/commands28/finite.md) · [Replay](finite-replay.md)

**Ordinary theorem.** For either choice of head, there is a closed injective operator F with exactly one closed fixed class and a computable sequence of pairs of raw endpoints, all fixed. Use the same paid left price as in [the bounded examples](surface.md). For every closed tag t there is a finite minimum μ(t) for reaching some actual endpoint. Yet at any finite price only finitely many **β-classes of tags** can reach the list.

This holds even with arbitrary changes of spelling of the tag. In fact for each fixed y, whether printed or not, and each h, only finitely many tag classes reach y within h. For each y in the fixed class all the prices to it are finite. The same F and the same list work for all h.

There is also a uniform comparison with the easier spellings. Given h there exists a single closed zero g such that for every closed x,

* g x has price greater than h to the whole list,
* it has price greater than h+1 to **every** easy spelling for that tag,
* g x =β g y if and only if x =β y.

Here a zero has no abstraction reduct. Although g exists, there is no algorithm that, given h, chooses even **one** tag of price greater than h. A halting oracle suffices to do so and every such selector computes a diagonally noncomputable function. [Selection proof](finite-choice.md).

The unboundedness is within one β-class of **solutions**. Different tags need not give different solutions. The minimum obtained by starting instead from arbitrary spellings of that fixed class is a different question. Q001 remains open.

## 1. Costs and sources

Use [C021](../../research/claims/C021.md) with closed data c and F equal to its classifier C or λx.Ω (C x). Write b₀=b and bᵢ₊₁=s bᵢ. The literal endpoints in B are E bᵢ and E (d bᵢ). Retain [the earlier half W](absence.md#1-planting-a-closed-tag) and X(t)=W(F,t) W(F,t). A root supply followed by decoding gives F X(t).

Fix t. Use exactly the left-arm price from [Surface §1](surface.md#1-precise-cost). A paid step is ordinary parallel β and may idle. A free step only selects redexes whose two children have **no** common closing substitution making both β-equal to W(F,t). All tests refer to the source of the step. Write

    reach(h,y) if ∃ u =β t, X(u) →* z ←* y with at most h paid left steps.
    Below(h,t) if ∃ y in B, reach(h,y).

The right arm is unrestricted. A spelling y is easy if it can meet F y with no paid step on the y side. The gate and hence both tests are invariant on the β-class of t. This includes the case where t has no normal form. Steps on free names or under binders use the same simultaneous-substitution test.

As in [the descent](surface.md#3-what-an-inexpensive-comparison-forces), any reach(h,y) at an easy y implies Below(j,t) for some j<h. Append the easy comparison, then peel the first supply from the comparison with F y. The resulting comparison uses strictly fewer paid steps and ends at an actual endpoint or back at y. Iterate in the second case. Thus the strict gap to all easy spellings follows from the minimum μ(t) alone.

## 2. A table inside one singleton

Let p(F) be the ordinary diagonal, (λx.F(x x)) (λx.F(x x)). Define V₀=X(I). At j=i+1 decode record i as a candidate closed x and finite evidence of F x =β x. Use the existing checker for a pair of finite reductions to a common target. If the check succeeds set Vⱼ=x and otherwise set Vⱼ=p(F). Enumerate all finite records, with a default on bad codes. Every fixed spelling occurs and all Vⱼ are fixed. Write F⁰ x=x and Fʲ⁺¹ x=F(Fʲ x). Print at level j

    Fʲ Vⱼ         and         Fʲ p(F).

In particular the very first left print is X(I). Use the same actual data and worker as in [Surface §5](surface.md#5-a-single-list-for-all-the-prescribed-values) with this numerical rule in place of its two ticket kinds. More explicitly, on the text code for an arbitrary proposed source u form Jᵤ=u sc(code u), the tuple actual(Jᵤ) and the chosen F as text. For worker input 2j or 2j+1 form the corresponding closed tree above and output its normal code. The additional loop constructs exactly j applications of the written operator. There is no computation on the represented function. The [ordinary compilation and reifier argument](../../reviews/commands28/surface-compiler.md) applies unchanged to these finite operations. Specialize the worker K to its own code only after constructing it. The resulting raw endpoints reduce to these literal prints, even under the stricter rule of §3.

Both prints at a row are fixed by congruence, hence both literal endpoints are fixed. For an arbitrary fixed x, choose j with Vⱼ=x and write y,z for the two endpoints. Then

    x =β F x =β F y =β F z =β F p(F) =β p(F).

The middle step is realization of the j-th link by C021, with congruence under Ω for the second head. This covers all closed solutions. Now each pair is β-equal already, so C021 implies injectivity. Cancel Ω at the coated head using its permanent application. This is the proof in Rows.collapse and Rows.injective.

Every fixed spelling y is convertible to X(t) for every t, so some finite left comparison exists. Alternatively a row for X(t) itself has a comparison by j paid supplies and their free decoding. The minimum μ(t) therefore exists. In particular μ(I)=0.

## 3. A stricter suffix

For the proof only, allow a second kind of free step. Require each selected operand to start with two lambdas and to be convertible to one of

* box u = λa b.u with a,b fresh, for any u in scope,
* π = λa b.a,
* the translation tr of a closed Scott number.

The third case includes the canonical weakening under any binders. This positive test is Seal together with the two literal lambdas. It is stable under renaming, substitution and further reduction, by congruence and because leading abstractions persist. It excludes the literal stage half D = λx v.v (x x v) even after a closing substitution. D is normal and uses the last binder at the head, excluding the box and π. The translated numerals are normal with a different head or number of arguments. It also excludes every W half by its single binder. The [first test](finite-plan.md) used the weaker negative condition excluding D under every substitution. The final proof uses the positive version throughout the suffix.

All actual deliveries are free under this stricter rule. For translated computation and restoration of application and abstraction use boxes as operands, and π to open boxes. Advance the unary index before passing it to next, incr or job. Those three external supplies use a translated Scott number. See Depth28.Delivery, including neverD, left and right. Neither j nor the number of free steps has to be bounded in advance.

In a comparison Probe(h,p,y) start from X(u) for some u =β t. Use at most h paid steps with the original free rule, then at most p paid steps with the stricter free rule. The right side starting at y remains arbitrary. To record the order use a word. Paid rounds contribute true, original free rounds false and stricter free rounds no letter. Fits reads the first h paid letters with arbitrary intervening free work, then permits original free work only up to the **first** additional paid letter. All subsequent rounds are strict-free or paid. A word which uses fewer than h initial paid letters can be padded at the split. Strict-free is allowed in either part. Thus reach(h,y) implies Probe(h,0,y).

The parallel diamond, residual rectangle, weak-head factorization and classifier projection retain the **entire word**. Each projection keeps a round even if its visible action becomes idle. In particular a strict delivery from y to v takes Probe(h,p,y) to Probe(h,p,v). An arbitrary comparison between y and v with k ordinary left rounds takes it to Probe(h,p+k,v). These use residuals of the **new** comparison after advancing along the original unrestricted arm.

## 4. Truncation despite arbitrary switches

If Probe(h+1,p,F y) holds, then Probe(h,p,z) holds with z=y or z a raw endpoint. Here is why the order is important. An unreleased pair with two tags in the chosen class cannot be a reduct of F y. Its first root supply has to be paid under both rules. Before that, internal steps can only change the two tags inside their classes. Remove that paid letter and all earlier ones. This leaves an admissible word at (h,p), including when the supply was itself a suffix step. Advance the left side past its decoder and use the exact word projection for F. This gives z. The proof uses the full pending-binder cases of C021. See stripLayer.

If h=0 and p>0, the word also fits (1,p−1). Thus a layer can be stripped at cost (0,p−1). At (0,0) no meeting with a literal F y is possible.

**Truncation.** If Probe(h,p,y) holds at any raw endpoint, it holds at an endpoint of level at most h+p.

Prove this by induction on h+p. If the original level j exceeds h+p, advance by the strict delivery. Strip layers of F from Fʲ v. Each layer removes one unit. If another raw endpoint appears, invoke the induction hypothesis there and use monotonicity of the budgets. Without such a switch a literal application of F still remains at (0,0), impossible. A switch may go to an arbitrarily high level. No bound on the level of an individual switch is used. See truncate.


## 5. From a bounded suffix to the whole result

Consider first a tight comparison. It starts at W(F,m) W(F,n) with m =β n =β t, allows up to p ordinary rounds and only strict-free work, and uses an unrestricted comparison arm from y. Its support is the set of possible t up to β. The [exterior proof](front.md) establishes the following fact, called Bottom in the input.

> For every p and every **fixed** closed y the support of tight comparisons is finite. No fixedness assumption on y, nor a recognition algorithm for fixedness, is needed.

Now prove finiteness of the tag support of Probe(h,p,y) for every fixed y, by induction on h with p and y arbitrary. At h=0, follow the initial free rounds until a first paid round or the end. Both tags can move, but the root is still present. This leaves a tight comparison, so Bottom applies.

At h+1 a hit implies y is fixed, since it is convertible to a fixed point. With no hit the support is empty. Otherwise fix any one comparison y ⇒ᵏ z ←* F y, once and for all, independently of t. Append it and strip one layer. The resulting probe at (h,p+k) ends at y itself or at a raw endpoint. By truncation it suffices to consider the two endpoints at each level through h+p+k. Each of these finitely many spellings, and y itself, has finite support by the induction hypothesis. This proves general. One more truncation proves finite support for hitting the whole list at any (h,p). Take p=0 to get the claimed result about the original gate. Arbitrarily many approaches to a fixed y may use different comparisons or different tag spellings. None requires choosing y after seeing the tag.

For the assertion about g, avoid the finite support below h simultaneously by [finite avoidance](late.md#2-passing-from-individual-tests-to-the-full-finite-list) on the tests for equality to its finitely many representatives. The zero so obtained reflects β by cancellation. Section 1 gives the assertion for easy targets. This use of finite representatives is existential. The [selection obstruction](finite-choice.md) is why no uniform algorithm is asserted.

## 6. Status and scope

The [initial theorem](Positive.md) Depth28.Call.unbounded uses explicit inputs Listable, Program and Exterior. The [direct Lean proof](Exterior.md) establishes Exterior for every c,F and applies it in unboundedRaw and estimate. The remaining Listable and Program inputs are the ordinary numerical listing and closed worker in §2. There is no machine-checked compilation of that worker here. [Independent reviews](../../reviews/commands28/finite.md) distinguish the original erasure attempt from the direct raw proof.

This removes the supplied finite ceiling of the bounded construction in the sense that μ is now unbounded for a **single** operator. It does not prescribe an arbitrary unbounded μ. A cheap-support estimate is insufficient to disprove a singleton. An application to the full count would need a further property, for example a way to turn a second class into effectively unbounded certified lower bounds on encounters with the first. Whether any finite count above one can occur remains open.
