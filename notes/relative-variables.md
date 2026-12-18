# Closing a fixed equation over one parameter

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840735444) · [Substitution](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840827827) · [Coefficients](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7841080056) · [Realizations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7841107732) · [Checks](../reviews/relative-variables.md)

Work with finite untyped terms modulo pure β, allowing divergence everywhere. For a unary operator fₐ depending on a free parameter a, consider the **closed** operator

    H y = λa.fₐ (y a).

Its fixed classes correspond exactly to open solutions x(a) = fₐ x(a) with no further free names. Send such a solution to λa.x(a). In reverse apply a fixed point to a fresh a. Recovery uses the binder supplied by H. No η is needed.

Here are two restrictions at finite count.

* Test **any** substitution a := s, including one with unbounded copying. If s needs a name b, even *one* periodic solution of fₛ omitting b implies that fₛ has a constant power at a free input. This solution need not arise by specializing an open solution. There is also a test for a single observation on a backward history.
* Suppose fₐ x = B(q₁(a),…,qₘ(a),x) where no qᵢ can reach an abstraction or the bare a. Unless fₐ has a constant power, one coefficient must contain arbitrary prescribed open terms, persistently. Even **every** tuple of zeros satisfying its tuple's equations must reproduce arbitrary terms built from that tuple in the very same coordinate. This can fail even when all literal patterns already occur in the original coefficient.

These are ordinary theorems. They constrain an operator with the indicated pointwise law. There is no such law assumed in [TLCA 25](../research/problem.md), which remains **open**.

## 1. A cut with a free parameter

A term **loses** a name if some reduct omits the name free. Otherwise it **needs** the name. Both conditions are invariant by confluence. Say that a property holds **persistently** in a term if some reduct has the property at every further reduct including itself. This too is invariant, and finitely many persistent properties hold persistently together. A zero has no abstraction reduct. All substitutions avoid capture.

We recall the [three-label calculation](substitution-kernels.md#2-arbitrary-labels). For terms R,Q with R x Q = f x at a fresh x, take

    V(d) = λv r y.y (v v d R Q)             box(x) = λy.y x
    M(d,e,l) = V(d) V(e) l                 S(d) = M(d,d,d) R Q.

Here d,e,l are labels and the names in the binders are fresh. Contracting at the two halves gives

    M(d,e,l) → (λr y.y (M(e,e,d) R Q)) l.

The argument l is discarded. The next contraction of halves discards d in turn. Hence M(d,e,l) = box(S(e)) and S(e) = f(S(e)). The same statements up to β apply when different copies of R,Q and each label have been reduced independently.

In a reduction mark inserted whole packets M. An exterior contraction may copy or erase them. The internal steps before opening just reduce the fields. At the displayed contraction mark the new packet, raising its generation by one from an initial zero. The surrounding unused binder and operand may remain pending. No step can use a whole packet as a syntactic abstraction. Parameters are free of the local binders. A packet of generation g may be read at a finite endpoint as

    box(f^(N−g) z)                                                        (1)

for a common N at least every generation seen. Reading just the marks in this way at both ends of the path respects β. At an opening use R (f^(N−g−1) z) Q = f^(N−g) z inside the box and discard the extra operand. At steps elsewhere use substitution or ignore changes to marked fields. Thus at the initial S the reading gives f^(N+1) z. If an observer of S can eliminate every mark, the same observer of that open power is equal to the endpoint. This last implication holds for several occurrences marked together.

## 2. First join, then substitute

Take I = λx.x, Q a closed normal code with Q I a = fₐ, and Rₐ = λx k.k I a x. To construct Q, in λa.fₐ replace each application recursively by j applied to the two translated children, then abstract j. Write Sₐ for §1 with these keys. Every

    Y(t) = λa.Sₐ(t)

with closed t is H-fixed. Suppose two inequivalent closed tags t,u give the same Y. We will get a single p > 0 from this collision. If there is no collision, λt.Y(t) injects all closed β-classes into the fixed classes.

Apply the equality at the **free** a and take a join of Sₐ(t),Sₐ(u). Track packets as in §1. No two opposite packets coincide since this would join the tags. No proper nesting is possible either. Each packet contains free a in both halves. A label is closed, the code and Rₐ are normal, and the remaining applications inside a half have locally bound heads. A single half is an abstraction and the two-half redex is not a packet. This argument precedes any substitution into a.

Choose p one greater than an upper bound on the two generation counts. At the join use (1) with N = p−1 and distinct inputs x,y on the two sides, forming Pₐ(x,y). Put Aₐ = Sₐ(t) = Sₐ(u). By restoring either set of packets using its fixed equation,

    Pₐ(x,Aₐ) = fₐᵖ x,                  Pₐ(Aₐ,y) = fₐᵖ y.                (2)

Now choose **any** finite set Γ of external names and any s over Γ. Put f = fₛ, A = Aₛ, P = Pₛ. Both equations hold by substitution. Even if s itself produces copies of both kinds of packet, we need no new disjointness argument.

On terms over Γ put D₁ = ⋂ₙ im fⁿ. Let X ∈ fᵖ(D₁) and take any observation C(x) over Γ, with repeated inputs allowed. Full histories X = X₀, f Xᵢ₊₁ = Xᵢ qualify, in particular periodic points. Let W = C(X). Then either

    C(fⁿ z) = W     for some n ≥ 1, z fresh,                               (3)

or W persistently contains a whole packet of §1 for the specialized keys, with fields reduced independently. This second conclusion holds separately for **each** label d over Γ with Sₛ(d) = A, using copies of d in all three fields.

Indeed write X = fᵖ h, h ∈ D₁. Both C(P(h,Sₛ(d))) and C(P(Sₛ(d),h)) equal W. Suppose each has a reduction eliminating all the marked packets of the indicated insertion. By §1, with a common sufficiently large k, the same equalities hold on replacing those insertions by fᵏ z at a fresh z. Write h = fᵏ b over Γ. Hence

    T(x,y) = C(P(fᵏ x,fᵏ y))         satisfies       T(b,y) = W = T(x,b).

By [open perpendicularity](../reviews/relative-variables.md) T(x,y) = W. In detail, pull each reduction to a representative over Γ back to T, masking subterms with the specialized name at their head. Join the two open reducts and push the masks forward. A first hidden head on either side would be visible on the other, which has neither x nor y free. Thus both names are absent at the join. Setting y = A now gives (3) by (2). So if (3) fails, one of the two starting representatives keeps a marked packet on **every** path. This proves persistence.

Finite H count ensures that all Sₐ(d(a)) give the same open answer, for arbitrary terms d(a). Indeed the closed map w ↦ λa.Sₐ(w a) takes only fixed values, so by the [finite range theorem](../formal/FrontierResearch/Flexible.lean) it is constant on closed inputs. Use w = λa.d(a), also allowing constant tags. Thus t,u for (2) exist and in the second outcome W persistently contains disjoint reducts of any finite list of terms Lⱼ(s). Put the whole list in one label λk.k L₁(a) … Lᵣ(a). Only the original tags used to get (2) need be independent of a.

**Loss of a name.** If s needs b and W loses b, use just d = t. The persistent alternative is impossible because Rₛ contains s as an operand to a bound variable. Thus (3) holds. If this test ever fails to give (3) despite the loss, the closed injection above exists, since the same argument works at every collision when X has a full history. Likewise if some fʲ z loses b for j > 0, take a b-free representative of λz.fʲ z and a fixed point of it over Γ without b. This gives a periodic X omitting b. The identity observation proves constancy of a power of f. For example, any specialization fₛ = f_c openly with c closed, s needing b and Γ = {b}, forces a constant power of f_c or the injection into H.

**Back to a closed operator.** If F = L ∘ R and H = R ∘ L openly, the maps R,L are inverse on fixed classes by the equations. The injection then transfers to F. This requires a factorization. Merely specializing to one argument of an H-fixed function can collapse infinitely many answers, as in [Open transport](open-transport.md#1-a-lifting-test-and-its-limitation).

## 3. A restriction on all realizations

Now write fₐ x = B(q₁(a),…,qₘ(a),x) with B closed, using multivariate notation. Suppose each qᵢ is a zero and qᵢ ≠ a. Let fᵣ x denote B(r₁,…,rₘ,x) for a tuple r, using boldface implicitly when the subscript is a tuple. A **realization** r of q satisfies all equations

    E(r) = G(r)     whenever    E(q) = G(q)

for terms E,G over just the tuple slots. Extra parameters can be abstracted out. The tuple q itself is a realization. The rᵢ may be open. A zero realization is one in which all rᵢ are zeros.

Suppose H has finite fixed count and f_qⁿ z needs z for every n, with fresh z and q the original tuple. Then m > 0 and there is one index i with both properties below.

1. For **every** zero realization r, the term rᵢ persistently contains disjoint reducts of any prescribed finite list of terms built from r by λ-contexts with no free names beyond the slots. Arbitrary closed terms qualify, as do arbitrarily many copies of every entry of r.
2. For q itself one may even ask for arbitrary terms over a, including the bare a. This stronger statement uses q directly.

In fact the proof gives a single equation and depth test transferring to every realization in 1. When q is jointly free, meaning substitution reflects every open β-equation, one may take r to be a tuple of distinct variables. This violates 1. Thus for such coefficients either fₐ has a constant power, in which case H has just one periodic class, or H has countably infinitely many fixed classes. Constancy at free a implies constancy of the same positive power of H by direct iteration. Fixed points exist by self-application.

### Finding the equation

Use §1 now with R = λx k.k x and Q = f_q, taking the literal presentation with the qᵢ inserted. Write S(q,d) for this implementation. The finite range theorem applied to w ↦ λa.S(q,w a) gives

    S(q,d(a)) = S(q,I)                                                   (4)

openly for all d(a). Join S(q,I) on the left with S(q,a) on the right.

On the left track the qᵢ insertions, including those inside Q. They can reduce internally, be copied or disappear. No such insertion can supply a binder to an exterior redex. At the join **every** free a on the left is covered by one of these disjoint marks.

On the right mark whole packets as in §1. Keep separate marks on the qᵢ outside packets. When a packet opens, mark the qᵢ in its newly exterior key as well. In a key reduced internally before opening use the corresponding residuals, which exist by the same zero argument. The only other a's exposed by opening are discarded arguments in (λr.N) a with r unused. Contract all these remaining discards at the join, tracking the left marks through these steps. This takes finitely many contractions, since they do not copy anything and no new packet is opened. Thus on the right every free a is inside a packet or a separate right coefficient mark.

A right packet ends in the bare argument a. Its left cover must include the **whole packet**, since no qᵢ reduces to a. Take each left mark containing at least one right packet. It cannot be inside a separate right coefficient mark, since those are disjoint from packets. So inside this left mark, replace the right coefficient marks by their corresponding slots and the right packets by one common box(x). No free name a remains. This is an expression D(r,x) over just the tuple slots and x. Indeed the whole left mark has no dependence on surrounding binders and the replaced sites also have none. For this occurrence of qᵢ,

    qᵢ = D(q,S(q,I))                                                     (5)

by (4) and the packet calculation. The list of occurrences is finite and possibly has repeated indices, with different D's.

**One of these D's satisfies**

    D(q,f_qⁿ z) needs z for every n ≥ 0.                                   (6)

Otherwise for each choose an n giving loss. Take N above all generations in the right history by at least all these chosen n's. Do the reading (1) on the right. In any chosen left mark the resulting expression, up to restoring the right coefficients by β, is D(q,f_qⁿ z) with the different initial copies of z replaced by f_q^(N−g−n) z according to their packet generations g. The loss survives these **independent** replacements. First give every copy of the free variable its own fresh color in the original loss reduction. Recoloring free names neither creates nor blocks any contracted redex, and none of the colors survives. Then substitute the desired iterates at the separate colors. Copies here are distinguished before reducing. All the left marks are disjoint and they cover every packet. Thus the entire reading loses z. This also works if there were no packets. By §1 it is f_q^(N+1) z, contrary to retention. This proves (6) and in particular m > 0.

### Transferring the equation

Fix i,D as obtained. Equation (5) holds at every realization, as does (4) for d = L(q) with arbitrary L in the slots. For any zero realization r, (6) holds with r in place of q. Indeed loss of z in a template filled at its other slots by zeros without z is equivalent to loss with the slots free. In a reduction to loss mark the inserted zeros, ignore internal steps and replay the rest with slots in place of marks. The reverse follows by substitution. This applies to D(r,fᵣⁿ z) with z fresh, independently of how many copies of the coefficients occur.

Hence for every label d = L(r),

    rᵢ = D(r,S(r,d)),                  D(r,fᵣⁿ z) needs z for all n.

No reduction of the displayed representative can erase all packets originating at that insertion of S, by the cut (1). Use for d a variable-headed tuple of the requested fields, including as many copies of r as desired. Every surviving packet contains the tuple with fields independently reduced. This proves 1. At q the very same argument works with arbitrary d(a) by (4), proving 2. In particular some qᵢ needs a even though we did not require this of every coefficient. The argument produces the **same i** for every list and every realization. No inference from agreement on all closed substitutions to open β-equality was used.

## 4. A coefficient with every literal pattern

Here the realization test adds information. Write Ω = (λx.x x)(λx.x x). Choose a closed enumerator E of unary terms, so E n̄ a = L(a) for every expression L(a) at a suitable Church numeral n̄. For instance enumerate closed de Bruijn trees by size using Church data, including the code of λa.L(a). Fold a tree to a function of an environment. At a variable look up the indexed entry, at an application apply the two evaluations in that environment, and at an abstraction return a binder extending the environment by its argument. Induction on the tree recovers the term up to β at the empty environment. Choose a fixed-point construction with the forward step

    P a n →* Ω (E n a) (P a (succ n)).
    q(a) = Ω (P a 0̄) a.

For example take P = W W with W = λw a n.Ω (E n a) (w w a (succ n)). Each finite list of open terms can be obtained as fields of a **single** variable-headed tuple in this enumeration. A finite advance exposes the tuple up to reduction by confluence. The Ω heads preserve the fields and their disjointness at every further reduct. This works after arbitrary specialization a := s as well.

Yet q is free. In a join of arbitrary expressions filled at q, mark the inserted zeros on both sides as in the [zero overlay argument](substitution-kernels.md#1-overlaying-occurrences-of-a-zero). Both families of surviving marks cover every a. Take any outermost mark of their union. Its last operand is the bare a. A mark of the other side covering that a must coincide with the first, since it cannot be a alone or extend outside the outermost mark. Thus the markings agree. Replay the exterior steps with a free slot to get open equality, including under binders.

For every closed B the pointwise action B(q(a),x) therefore gives either a power constant in x or an infinite fixed count for H. For instance take B(v,x) = Ω v x. The action retains its input at every depth, so the count is infinite. This example passes even the persistent list test in §2 for every specialization. Indeed any X from the first image is Ω q(s) V for some V, a zero. If C(X) cannot be made constant as in (3), no reduction from this presentation in C can erase all copies of the inserted zero. Otherwise replay would give loss of the free input in C(z). Each copy can carry the requested tuple inside q(s), by choosing that representative in advance. Thus literal occurrence alone does not explain the exclusion by a realization.

## 5. Limits and next question

Taking a as a coefficient always gives a presentation. It destroys the covering step in §3. Taking s closed in §2 removes the premise that s needs a name. For the constant-in-a choice fₐ = F the injection into H exists whenever every power of F retains its input, including operators F with just one fixed class. A simple example is the [contractive injection J](contractive-tails.md#1-contracting-all-the-lists-together) with no prescribed links. Its powers are injective on closed classes, hence retain a free input. Its only periodic point is its fixed point. Thus all closed evaluations of all the lifted solutions there give just one class. This rules out a general descent by evaluation.

In [Argument shift](argument-shift.md#3-when-the-calls-can-overlap), one can similarly take the join at a free argument before specializing it if the hypotheses controlling overlaps hold there. A shift can still synthesize overlapping calls already at the free argument. Also, comparing the bodies of two pointwise solutions does not supply a collision when the finite count is known only for one closed specialization.

### Why rotating the factors cannot always work

Suppose H = R ∘ L is pointwise and nonconstant at a free input. Then F = L ∘ R has a binder reduct on a free input. Indeed, if L y displays a binder, substitute R x. If L y = y then F and H agree openly. Otherwise L y is a zero distinct from y. Join R(L y) a and fₐ(y a) at fresh y,a. On the left every surviving y is **strictly** inside an a-free reduct of L y, by tracking zeros. On the right every y has immediate parent y a, impossible in that a-free mark. So the join omits y. Abstract back over a using the binder of H, contradicting nonconstancy.

The same obstruction applies to any finite chain of k positive rotations ending at H. Compose the L's from the first to the last and the R's in reverse. The two composites in opposite orders give Fᵏ and Hᵏ. This follows inductively by R ∘ F = H ∘ R at each rotation. Since Hᵏ is pointwise, either Hᵏ is constant or Fᵏ has a binder reduct on the open input. Thus the identity already precludes a universal reduction in this way. And any proposed example with two fixed classes and a fixed zero would preclude it too. Having two classes rules out the constant power by bijection, and substituting the zero rules out the binder.

**Next question.** For a hypothetical finite count above one, can the coefficient equation (5) with (6) be forced at a zero without producing a pointwise operator by rotations? The proof uses the free a to force a cover of a whole packet. At an ordinary closed collision a proposed marker can be synthesized outside the coefficient marks. Nothing here proves the required cover in that case.
