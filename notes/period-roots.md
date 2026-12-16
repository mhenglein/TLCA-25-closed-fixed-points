# Periods forced by finitely many observations

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7763136863) · [Review and controls](../reviews/period-roots.md) · [Periodic actions](../research/approaches/A113.md)

Can a change of operator preserve the fixed points but eliminate all longer cycles? For one uniform way to try this, **every rotation of periodic values lifts to a genuine closed orbit**. The unobserved part of the term may grow without bound. Closing its recursion is the point of the argument. A finite recoloring alone can fail even for a single rotation of length two.

## 1. The precise restriction

All terms are pure untyped λ-terms. Equality is β-conversion, without η. Write S(F) for the fixed classes of a closed F and P(F) for its periodic classes, throughout on **closed** inputs. Membership in P(F) means Fᵈ X = X for some positive integer d. No normalization condition is imposed. Capital letters for closed terms can also denote their actions on classes.

Take a nonempty finite set M of distinct positive lengths and expressions

    G(f),   E(f,a),   πₘ(f) for m in M

with free variables among those displayed. Suppress the f parameter. Write ≈ for contextual β-conversion extended by one equation f a = a on rigid letters. Require

    G E ≈ E,        πₘ E ≈ a,        πₘ (Gᵐ z) = f (πₘ z).             (1)

The last law is **ordinary open β**, with f and fresh z free. A law on a promise of fixed inputs would be much weaker. The first two laws state what the encoder and readers do on one common symbolic fixed input.

For any closed specialization f := F let T act on a product of tuples, one per length. Its m part acts by

    (v₀,…,vₘ₋₁) ↦ (v₁,…,vₘ₋₁,F v₀).

**Theorem.** The action of T on tuples from P(F) embeds into the action of G(F) on P(G(F)), with all least periods preserved. In particular

* |S(G(F))| ≥ |S(F)| raised to the power |M|.
* If F has two distinct fixed classes, G(F) has an orbit of exact length m for every m in M.
* If the same G supports arbitrarily large finite menus with (1) for each menu, then two fixed classes of F already force infinitely many fixed classes of G(F). The sections may vary between menus.

This is an embedding on classes. No single closed map realizing that embedding is asserted. For one length m = 1 and one reader the bound on fixed points gives only the original count. For one length m > 1, two fixed classes rule out eliminating proper periods this way. This restricts a route from a finite count to the special shift of [A006](../research/approaches/A006.md). It does not establish an unrestricted count.

## 2. What the readers actually inspect

Put qₘᵣ z = πₘ (Gʳ z) for 0 ≤ r < m. Write q⁺ for the next reader around that circle and ε for 1 on the last edge and 0 elsewhere. Then

    q E ≈ a,                 q (G z) = f^ε (q⁺ z).                    (2)

Every q E has an ordinary normal form fʷ a. Indeed [alignment](symmetric-proofs.md#2-the-two-paths-and-the-last-block) gives β-reducts of any two ≈-equal terms that differ only in the lengths of blocks fᵏ a, including k = 0. A β-step replays across this relation because a block cannot supply a binder, and copying or erasing moves a block whole. For transitivity join the two reducts in the middle by confluence and replay on the two outside terms. This proves the assertion from the generators, also under binders. Apply it with the second term a.

Here are details of the finite observation used below. Inspect an input as an open Böhm tree, exposing a node

    λy₁ … yₜ. c N₁ … Nₗ

by head reduction before supplying the bindings for its local variables. Use fresh names, retaining free f and a. A node with no head normal form is undefined. Each defined finite prefix can be exposed by ordinary β-reduction, first at its root and then in the indicated children. Head labels and child terms up to β are independent of the reduct by confluence. One can replay open head steps on aligned syntax until a block is reached. At an applied block, the extra arguments remain attached to the block as a whole. Thus alignment need not preserve arbitrary Böhm heads and arities. For example a I and (f a) I are aligned.

Evaluate a reader applied to this input by ordinary call by name. At a request for an input node, consume its displayed binders from the stack, push its children with the current bindings as delayed operands, and follow the binding of its head variable if local. For rigid f, require exactly one pending operand, output f and resume at that operand with empty stack. For rigid a, require no operands and finish. A binder with no operand left, any other rigid head or a wrong arity would prevent success. An operand can be supplied by the reader itself or passed between different visits to the input. Positions recorded are in the **open input tree**, independent of the environments at the visits.

Why does the procedure terminate on a reader giving a word? Ordinary normal order reaches that normal form by standardization. Between a request and the next variable head, open head contractions are still head contractions after the environment is substituted. At a leading binder consume the supplied argument immediately in the ordinary run, then continue the open calculation under that binder with the enlarged environment. Before reaching a variable, substitution cannot change the next head redex. An unending open calculation would require infinitely many ordinary head steps or exhaust the stack at a binder. Both are impossible here. Equivalently, each request batches the ordinary steps up to a variable, leaving the child terms as closures. Following a binding without a contraction only follows links to earlier environments. Decomposing a finite application spine is finite as well. Thus a successful ordinary run visits finitely many positions in this presentation.

A free a in a successful visit must have no arguments. In particular an applied block fᵏ a with extra arguments cannot be visited, since its rigid head would have the wrong arity. A subtree fᵏ a with no extra arguments, after consuming any leading binders, can only be entered with empty remaining stack. It ends the entire computation. Collapse such terminal chains to single sites, preserving the binders above each chain. A bare head f receiving an **external** operand is not such a chain. Nor is f applied to a child whose head is a local variable that happens to be bound to a in this run.

Consequently a successful visit trace is unchanged by alignment once terminal chains are collapsed. The only possible difference is the number of final f outputs. In particular q on G E makes precisely the same requests in the collapsed tree as q on E, by (1). A reader may use many other nodes on the way, including the same node at different arguments. Since q does not contain a, its final a comes from exactly one terminal site in its input.

## 3. A finite template with independent terminals

Take the union of the positions requested by all q on E. This is a finite prefix. Expose it in E and form W(x,h) as follows.

* At each terminal site i replace the whole fᵏ a chain by a distinct fresh variable xᵢ.
* At each maximal omitted child j put a distinct fresh hⱼ applied to **all** local binders on its path, in order. With no binders put just hⱼ.

Substituting back the removed chains and the omitted subterms abstracted over their path binders recovers E up to β. Denote this substitution by σ. Using all the binders allows arbitrary dependence on them, with no η step. By replaying the visits we get ordinary open equalities

    q W = f^u(q) xᵢ₍q₎.                                                (3)

All sites occur as i(q). Only the final chain has been removed from each answer.

**Key step.** There is an ordinary open equality

    G W(x,h) = W(Hx, U(x,h)),         (Hx)ᵢ = f^bᵢ xₚ₍ᵢ₎,             (4)

for some nonnegative integers bᵢ, site map p and finite family of expressions Uⱼ, possibly using f. There is no condition on how U uses or copies its arguments.

Indeed (2) and (3) show that each q (G W) gives a word ending at a free x even with h and x unfilled. Compare the visit trace with that using (G W)σ. The latter input is β-equal to G E. On the open run, a head h cannot be visited, since it is rigid and cannot appear in the word. A head x can only be visited with no arguments, as the last letter of the word. Substituting σ therefore preserves every request up to that x and can only append the removed terminal chain there. In more detail, at a queried open node whose head is local or f, the exposed head normal form specializes to one with precisely those binders, head and number of children. The specialized children carry the same substitution. A queried open node headed by x has zero children and specializes, after the same binders, to fᵏ a. These are all the cases. This comparison is in the direction from a **successful open run** to its instance. Inferring open success from a successful instance would be invalid.

By §2 the specialized requests have exactly the collapsed prefix chosen in E. Thus G W already exposes that prefix, with each terminal occupied by a chain f^b x instead of fᵏ a. A chain is measured in the open subtree, without following local bindings. Along a terminal chain in the instance the only possible open heads after its initial binders are unary f and a final nullary x. A local head, a binder in the middle or an f with an external operand would persist as such in the instance. No h can supply part of the chain. This also shows that two visits to the same terminal give the same p and b regardless of environment. Expose this finite prefix by β steps and take Uⱼ to be the remaining j-th child abstracted over its local binders. This proves (4).

## 4. Rotation and exact period

Read (4) with q and compare with (2) applied to W. The words on free variables are normal, so

    p(i(q)) = i(q⁺),              u(q) + bᵢ₍q₎ = u(q⁺) + ε.

Following m steps returns to the first site and sums the b's to one. Its least cycle length divides m. A shorter cycle repeated at least twice could not have integer total one over those m steps. Hence this cycle has length m, and precisely one of its entries has b = 1. Different lengths give disjoint cycles. Since all sites are read, this exhausts the sites. After choosing each starting site just after its unique edge of weight one, H is exactly T.

Specialize f to F. The powers Fᵘ in (3) are injective on P(F). For two periodic arguments, apply enough further powers to reach a common multiple of their periods. Thus if two filled templates with periodic x values are equal, their entire x tuples are equal, irrespective of the h values.

Every tuple of periodic values has a finite T-orbit, since Tᵐ on its m part applies F once to each entry. Take a tuple of least period d and closed representatives x⁰,…,xᵈ⁻¹ along this orbit. To close the hidden state set

    Uᵣ(h) = U(xʳ,h),
    h⁰ = (U_{d−1} ∘ … ∘ U₀)(h⁰),       hʳ⁺¹ = Uᵣ(hʳ).

These equations on β-classes admit closed solutions. With at least one hole, use a Church tuple of the hole values. Make each update a closed term returning the tuple of output expressions evaluated on projections. Apply the ordinary fixed-point theorem to the composed update and take projections. With zero holes there is nothing to solve. Then yʳ = W(xʳ,hʳ) satisfies G yʳ = yʳ⁺¹ including the wrap. Its period is exactly d by (3). Different tuple orbits have disjoint lifts by the same test. Choosing one lift per orbit proves the embedding. One can select representatives by least syntax codes, without asserting effective choice.

A T-fixed tuple is constant on each cycle with one freely chosen F-fixed value there. For an orbit of exact length m > 1 put one of two distinct F-fixed values in one position of the m part and the other value everywhere else. This proves the consequences in §1, including for divergent representatives.

## 5. Why a colored reduct is insufficient

Here is the [history control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7763366716). Use literal Church tuples, with pair and cons both abbreviating λk.k x y. Let R be one m-rotation, m ≥ 2. Use projections from arbitrary inputs, so that

    G z = pair(R (first z), cons(head (first z), second z)),
    π z = head (first z),
    D = λd k.k a (d d),       E = pair(⟨a,…,a⟩, D D).

Here head projects the first tuple coordinate. The open law of (1) follows by reducing projections on the m newly constructed tuples. The two symbolic laws hold since D D unfolds to cons(a,D D).

Color each occurrence of a in any finite β-reduct of E independently with two distinct F-fixed values. Its history is eventually constant. Before coloring, the only redex unfolds another cons. After coloring, even if the two remaining copies are Dᵥ and D𝓌 with different entries, Dᵥ D𝓌 unfolds to cons(v,D𝓌 D𝓌). Suppose the visible tuple is nonconstant. No two future states are equal. Otherwise some future state would return after d > 0 steps. Its visible tuple then repeats with that period, and repeating the return prepends arbitrarily long copies of a nonconstant block to the same history. A sufficiently distant digit projection contradicts eventual constancy. Only the implication from equality to equal projections is used.

For an actual return let v₀,…,v_{d−1} be the successive values pushed in one period. Use V = λt.cons(v_{d−1},…cons(v₀,t t)…). One contraction of V V inserts the whole block in reverse chronological order above V V. The state with that history returns by ordinary β, and the visible tuple detects its least period. This is the missing recursion in a coloring argument.

## 6. Scope and resumption

The [finite-color](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7763277471) and [bounded-occurrence](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7763426600) approaches motivated the question. Neither transport of residual labels through arbitrary joins nor a bound on live occurrences is used above. The stronger assertion about an open map on nonperiodic inputs in the bounded sketch is separate.

[Q001](../research/problem.md) stays open. In particular no symbolic section or open law (1) follows here from the bare existence of two closed fixed classes. The next test is whether one can replace (1) by a finite observation of **actual** fixed inputs, still forcing enough independent sites for infinitely many fixed classes. The danger is a hidden child or a substituted value being called as an operator. The inference to (4) uses open success exactly to exclude that.
