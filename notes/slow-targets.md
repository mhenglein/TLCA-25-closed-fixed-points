# What a fixedness proof must copy to advance a slow target

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7828007422) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7828237420) · [Checks](../reviews/slow-targets.md)

Can a long serial prefix separate the two classes in [Nested cuts §6](nested-cuts.md#6-an-operator-with-a-conditional-count)? One fixed time allowance would miss arbitrarily slow rivals. We can make a single prefix test arbitrarily long reductions. The test reads the actual duplication of a binder's history. The length of the computation alone is immaterial.

**Result.** For a finite count in any of the total list schedules below, for each n some printed input must force a particular chain of n transmissions **in every proof of its fixedness** against the literal field. In fact one input must resist all the comparisons of §1 at once. Violation gives a closed injection of the entire closed β quotient into the fixed set. Section 5 gives an instance escaping all the earlier parallel time tests in [Protected evaluations §6](protected-evaluations.md#6-a-necessary-condition-on-the-unrestricted-instructions) where the new test gives this injection.

There is a limitation at the level of two steps. The **same two events** in one proof can, in a single comparison, supply a pair of identities at one slot and a pair of unused binders at another (§6). An ordered match does not recover the particular copies. Whether all inputs of the negative schedule can pass a comparison test is unknown. These are ordinary proofs on arbitrary finite λ-terms modulo pure β. [TLCA 25](../research/problem.md) remains **open**.

## 1. The test

Use either the [two-controller list](nested-cuts.md#1-the-list-and-the-new-terminal) with the prints of its §5 or the [one-controller list](protected-evaluations.md#1-the-operator). Let B be the literal installed field, F = λx.B[x]. At each address and each side i, the raw print is

    B¹⁰[Mᵢ I],                 Mᵢ →* λu.Ŷᵢ,                 Yᵢ = B^(Nᵢ)[xᵢ],

where the exponent is Nᵢ ≥ 10. Use the hat that replaces each application by u applied to its two translated parts. Decode in two parallel rounds. Each xᵢ is closed and fixed. Include the defaults in the indexing. We use S = A A I, A = λl v.B[l l v], with S →² B[S]. A specialization is literally Y(Z) where Y(z) is fixed in the open template, using a variable in place of each normal controller as in [Protected evaluations §6](protected-evaluations.md#6-a-necessary-condition-on-the-unrestricted-instructions). In particular S is one. The test also applies when the two ends are not all in the same class, provided the stated fixedness and program hypotheses hold.

**Which two steps count?** Use individual β contractions. For two events e before f on a forward path, start the [ordered histories](splitting-heads.md#getting-an-old-operand-edge) immediately before e, with separate letters on every node. When contracting a redex of application word a and binder word b, prefix v A[b] to a copy at the occurrence with word v. Then prefix a R[b] to the result. R[b] and A[b] are individual bracket symbols containing a word. Write e ↝ f if the binder contracted at f has word

    p R[b] q A[b] r                                                        (1)

for b the binder letter of e and **nonempty** words p,q,r. The two displayed symbols must occur at the outermost level of the word. Reset separately for each e. Equivalently on the original path one can just give e two fresh symbols. Its singleton binder goes away at that step and no other contraction there can use it as binder word. A chain of n links consists of n+1 events in increasing order with (1) at each adjacent pair of the selection. Intervening events are allowed.

Fix n ≥ 2, H = 2n. Use finite chains of the following operations on literal terms, adding their costs c. Costs are in units of 1/H of one field, called ticks below.

* Arbitrary β expansions cost zero.
* Each parallel round costs one tick, including nested contractions of pre-existing redexes.
* A whole forward path with no chain of n links costs H−1 ticks, regardless of length.
* Normalizing a disjoint family of normalizable subterms simultaneously costs 4H ticks.

**Sufficient condition for count ℵ₀.** Suppose that for this n, at **each** i one can go from xᵢ by one of these chains to

1. a specialization with c ≤ H(Nᵢ+1), or
2. Bʳ[xⱼ] with c ≤ H(Nᵢ+5) and H Nⱼ + c < H(Nᵢ+r), for some j and r ≥ 0.

The claim includes the closed injection. In particular a join xᵢ →* V ←* B[xᵢ] with no chain of n links on the left suffices at i. Use the second case with j=i, r=1 and reverse the entire right arm for free. Conversely, at a finite count for every n there is a single i defeating **both** alternatives. It forces a chain of n links even if the right arm is unrestricted. There is a stronger restriction on the left arm of each proof xᵢ →* V ←* Bʳ[xᵢ] with 1 ≤ r ≤ Nᵢ+5. It cannot even be partitioned into r consecutive pieces all missing such a chain. Otherwise the total cost would be at most r(H−1).

The new sufficient test includes the earlier one. An allowance of n parallel rounds per field in the earlier test uses at most H ticks. Section 5 shows strictness.

## 2. Counting partial openings

Let J = λu v.u v, I = λu.u, K = λu v.u and C = λu v w.u w (v w). Use the normal SKI data Q for the closed operator λk x.B[x], with the leading test C I I I (K I I) as in [Protected evaluations §§2–3](protected-evaluations.md#2-two-ways-to-supply-a-controller). Thus Q J I I I reduces to I, inspecting the tree, and Q J C K I reduces to that operator. In an application spine write s^[l] for l separate copies of s, **left associated with all the other terms**. Omit them for l=0. Put

    D    = λr s q k.q J I I I (q J C K I k (s^[H] r r s q k))
    Δⱼ   = I^[H−j] D D I              (0 ≤ j ≤ H)
    Tⱼ(v) = Δⱼ Q v,                    T(v) = T₀(v).

D is normal. Outside v, Tⱼ(v) first has exactly H−j consecutive identity contractions, then D D. The latter creates no redex in the body until the following I is supplied at s. That supply creates the whole Δ₀ under the waiting q,k. In particular the prefix Δⱼ goes to

    λq k.q J I I I (q J C K I k (Δ₀ q k)).

Supplying Q,v and using the two traversals gives B[T(v)] for **any** v. This direction affords the closed family of fixed inputs. Repeating the opening with exterior field waves and developing v once per wave overtakes every finite reduction. Each wave extends full development, including for a tag that never normalizes.

Use the finished fields of [Nested cuts §1](nested-cuts.md#1-the-list-and-the-new-terminal). In a completion every old wrapper a u stays whole, with work allowed in u. All new wrappers have payloads descending from raw prints. This uses the six-operand stage and four-operand terminal, with normal generators. Follow one wrapper in each of d successive finished fields to a literal Tⱼ(v) for **any** last operand, keeping local names free. Such a display costs Hd+j. Allow d=0. Let δ(U) be the minimum of these costs over reductions from U, with infinity for none. The minimum number of fields ending specifically at T₀, ignoring the tag, is

    ⌈δ(U)/H⌉.                                                            (2)

Indeed a positive phase can finish one opening and take the old wrapper. A display at phase zero already has the prescribed form.

**Transport.** Each operation of §1 increases δ by at most its stated cost. Expansions just prepend. Across a parallel round use the parallel diamond. In the terminal the only possible work outside the tag is one step of the prefix, as the next redex is new. At phase H complete one opening if necessary. This costs nothing extra beyond the H already counted. Exterior completions keep the wrappers and do not have to work in their payloads.

For an ordinary forward path use a residual rectangle projecting it across the displayed reduction. We need the following exact implication. When consecutive identity contractions occur in one projected prefix, the supplying events satisfy (1). The same holds for the last I D and D D. Indeed at I U with U a binder, the next contracted binder is that very operand with the variable prefix and the result prefix. Its word has form (1). A step outside a closed prefix can move or copy it but cannot change such a binder word, since it is the operator of an already present redex. Before the first identity acts all required later arguments are normal.

Here is why this is a statement about **events** in the original path. At the row for e in the rectangle renumber the input to that row. Label the vertical reduction out of that input with the same rules. A residual of e on the other side has the same singleton binder. Only its application root could have acquired an exterior prefix. The ordered residual squares commute with these labels. At a contraction outside a redex, substitution into the redex acts in the components and any prefix on the whole redex lies on the application. For an interior step in the operand, its intervening root prefix survives contraction at the root. For an interior step in the body use substitution composition, with the variable prefixes in order. At a shared redex do the identical labelled step. This gives the same labelled term by the two sides of each development square, including when one copy was already consumed vertically. Continue from the end of the e-row up to f. The binder word on a surviving f is exactly its word on the supplied path. Two successive prefix steps cannot come from the same row, since the latter redex has just been created, and developments contract only residuals. This proves the implication. It does not say which copies had already supplied other brackets.

Suppose the path has no chain of n links. If D D does not fire in the projected terminal, at most n identities can be removed. If D D does fire, at most **n−1** identities preceded it by the last pair calculation. After the s supply, on every line of descent of the new Δ₀, at most n identities can fire. This is a full prefix of H=2n identities, so no such D D can fire. Consequently the total increase is at most

    (H−j) + n ≤ (n−1) + n = H−1.                                         (3)

For the last completion, if necessary supply s first. Replace the newly created Δ₀ and all its partial phases by a fresh c. The identity steps in it become equalities and all other steps replay. This is valid even under the two waiting binders. From the term at the supply the ordinary traversal with c gives B[c Q v]. Join with the projected reduction and finish the exterior from this last side, keeping the old c Q with its possibly reduced tag. To realize the join with c replaced by Δₙ, first advance each surviving partial copy independently to that phase and then replay the open join. This proves (3) without advancing a copy past the stated bound or choosing one particular copy in advance.

**Simultaneous normalization.** Apply the [box projection](normal-inputs.md#1-a-projection-for-any-literal-target) to the full terminal of (2), or directly to a partial one as follows. It suffices to show that the erasure of any internal normal form of the decorated terminal reaches at most four additional fields with a full terminal. Use inert unary boxes, erasing them after the internal normalization.

Mark the entire Δⱼ from generation zero, including its intermediate phases through the supply at s. Until supply, the erased prefix is closed and has only the serial step. At supply mark the new Δ₀. Other steps treat each prefix as a whole. In a boxed prefix, a box on a required operator blocks. When an identity fires, boxes at its variable and at the root of its application accumulate on the next operator. Thus all tests before the supply are determined by the decorations of this prefix. A box around the entire prefix does not prevent any internal step.

From generation one both D halves come from the original operand D. The identity supplied at s comes from the previous final identity. Only outer boxes can accumulate on these passed arguments. Starting at generation two the new spine and all r,s sites are from the original right body. The interior of the supplied identity is unchanged. A blocking box at the **operand** r or the final s in that body is passed on to a tested operator in the following generation at latest. All other internal operator tests are already made in generation two. Thus either the first blocked generation l is at most three, or every generation can fire. The shorter initial stack in a partial phase matters only at generation zero.

To see the consequence, truncate the marked succession at generation m by a fresh c, replacing each earlier prefix including its partial phases by the displayed two-binder supply result with the next replacement inside. Marked steps become equalities. This gives the same open replacement argument as [First split §6](first-split.md#6-counting-the-solutions-including-divergent-terms). In the unblocked case an internal normal form would have no surviving mark. Choose m beyond every generation used. After erasure, the modified source also gives Bᵐ[c Q v], whose old choices retain c in every completion, impossible for a c-free result. In the blocked case surviving marks are in generation l. Use m=l+1. After erasure those marks can finish their current phases through supply. Join the truncated calculation to the literal m fields retaining c Q on the old choices and restore Δ₀ for c. This gives at most four more fields, also when there were boxes around parts of Q or v. Normalizing the terminal internally first in the box projection and then finishing the exterior preserves the d earlier wrappers. This proves the 4H charge.

## 3. From a comparison to a raw print

Put μ = min δ(raw) and h = ⌈μ/H⌉. The minimum can use the unnormalized indices since their normalizations are reducts. We check the two facts needed from [Protected evaluations §§3–6](protected-evaluations.md#3-root-reflection-and-the-open-decision) for this new syntax.

**Specializations.** No specialization can have a phase-zero display of depth d with d+3 < h. First, even one guaranteed open level excludes a root hit T(v) after installation. Here a guaranteed level means existence of a finished field reduct before installation. The open weak head path to the binder persists under substitution. At a possible stop for T, with H+4 operands, compare the demanded normal parts before the last operand by head tests, below binders at fresh names. A first difference capable of repair by installation must have a free controller as head. A missing head stays missing and a different rigid head cannot be repaired. The H initial identities are required in succession, as is the spine to the traversals in the active D. The all-I traversal requires all nodes of Q, and the leading SKI test requires the supplied J,C,K,I. These are the [two traversals](protected-evaluations.md#head-tests). A hole in an unused operand or the recursion does not affect the calculation. Thus either the computation stops at a controller head before the field binder, or the exact closed operator λk x.B[x] is supplied, regardless of the last operand. The latter gives a field with its **installed** controller still visible inside the normal stage generator. Such a field cannot join a field with the controller free, by [recovery in the generator](protected-evaluations.md#1-the-operator). Both cases are impossible.

For positive depth take the [early cuts](nested-cuts.md#4-all-earlier-operands-at-once) openly and specialize. A prescribed head step in a stage or tail without a binder reduct cannot strike the identity redex of the display terminal. Every prefix from that redex through the whole call admits a binder. Any work in the last operand is allowed. The normalization charge just proved and the marked old wrappers therefore give either an earlier payload with a full display one shorter, or a raw display of depth at most d+3. The latter is excluded. Descend at the earlier payload, which is openly equal to the fixed input or to a power of at most ten fields on a neutral print. At a positive power, continue by the same rule. A neutral can first be reached after at least eleven choices. At that point the open term reduces to the neutral normal form, with controller head. Abstract the controller or controllers before supplying their normal values, normalize the operator for four fields, and supply the values. Those one or two head steps may be taken first by exact factorization, also at depth zero since the stop has H+4 operands. This yields a raw display at depth at most d−11+4+10, impossible. This is the descent of [Protected evaluations §6](protected-evaluations.md#prices-at-a-minimizing-input) with full displays and the same four-field allowance. In ticks it excludes

    μ > δ(Y) + 4H−1                                                        (4)

at every specialization Y. Indeed rounding δ(Y) up to the next multiple costs at most H−1.

**Distinctness.** If μ is infinite then no reduct of any raw print is convertible to any T(v). A common reduct could be continued on the T side to cofinal waves with a full terminal. Moreover T(v) =β T(w) implies v =β w. Here are the details of the mark check for the [completed join](protected-evaluations.md#reading-the-input-of-a-call). Complete a join to d fields on the w side using canonical waves with T(w′) at the end, w →* w′. On the v arm truncate as in §2 beyond all reached generations and d, at m. A mark is always nonnormal. None can be in a normal component in the finished exterior. A mark overlapping an exterior stage or terminal spine would have to have head I, D or the waiting three-binder operator before the s supply. None is f or g. In particular D has four binders but its body is headed by its **third** variable, unlike g. At T(w′) the only matching prefix on the head spine is the full Δ₀. A proper phase ending in the final I cannot match an initial part of the spine before D D I, and the first D is normal. Other marks could be inside w′.

In the open join from Bᵐ[c Q v] the old c path must choose the designated wrappers down through those d fields. At a first disagreement restoring Δ₀ would equate an iterate on T(v), hence T(v) itself, to a raw reduct. Every earlier replacement after restoration is convertible to its original prefix. Now compare B^(m−d)[c Q v] with the terminal of the translated join. If unmarked at its head it can open m−d times, leaving a binder-capable call against the neutral. The c path stays old as the literal new prints do not use c. If marked at generation g, it gives B^(m−g)[c Q w′ₘ], with w′ₘ the translated operand. The powers must have equal lengths for the same reason, and cancellation at free c gives v =β w′ₘ. Restore Δ₀ to obtain v =β w. The converse follows by congruence. This proves the closed injection, with no assumption on v,w.

## 4. The minimizing input

Suppose μ finite. Put L = minᵢ (H Nᵢ + δ(xᵢ)). At a raw minimizing display the ten outer fields must be read at old wrappers. A fresh departure would cost at least H+μ. Normalize Mᵢ for 4H, then decode for two ticks. Thus δ(Yᵢ) ≤ μ−6H+2. Its Nᵢ old choices are forced too. Consequently

    L + 6H − 2 ≤ μ.

Choose i minimizing **L**. In particular δ(xᵢ) ≤ μ−H(Nᵢ+5). A chain in case 1 of §1 would give δ(Y) ≤ μ−4H at the specialization, contradicting (4). A chain in case 2 would give δ(Bʳ[xⱼ]) ≤ μ. All r choices have to be old, so

    H r + δ(xⱼ) ≤ δ(xᵢ)+c,
    L ≤ H Nⱼ + δ(xⱼ) ≤ L + H Nⱼ + c − H(Nᵢ+r) < L.

Both are impossible. This proves the sufficient test by §3 and countability. The argument for its necessary consequence uses the same i for arbitrarily many comparisons at the chosen n.

## 5. A schedule that defeats the parallel test at every scale

Use just one normal controller. At address j ≥ 0 put Nⱼ = j+10 on both sides. Use S at each back. For the front use the **different** delayed call of [Protected evaluations §6](protected-evaluations.md#slowing-the-rival), with the closed compilation Q of §2 and a fixed closed tag I.

    Eₘ = λu₁ … uₘ r q k.q J I I I (q J C K I k (r I^[m] r q k))
    Uₘ(v) = Eₘ I^[m] Eₘ Q v,           xⱼ = U_{mⱼ}(I).

The first m contractions consume unused binders. The remaining opening to B[xⱼ] takes a bounded number C of individual contractions independent of m. Decode the fixed Q before applying its value to the tag and the recursive argument. No step in that argument is needed.

Choose mⱼ ≥ j+2 strictly increasing and at least the number of steps on the left of some join of xₗ to S for every l < j. The schedule is effective. Use the [program recursion theorem and normal controller compilation](protected-evaluations.md#5-installation-and-count) to have the syntax of the installation before computing the table. At j compute the earlier rows recursively and find those joins by enumeration. Inductively each earlier front terminated. Its fixedness is the opening just given. Opposite expansions at its address identify B on that front raw with B on the back raw. The raw terms give powers on xₗ and S, so xₗ =β S. No run at j or a later address is used to prove that equality. In particular the earlier join searches terminate. This proves totality by ordinary induction, even though the controller occurs in Q.

The new test gives the full count ℵ₀. In fact choose n > C+1. The mⱼ initial dummy events on the left path to B[xⱼ] insert **no** A symbol for their own binder. Even arbitrarily late events on that path cannot receive it. All chains are bounded by the fixed remaining length. Use §1 with the self comparison. The backs are specializations.

For clarity the older test allowed an arbitrary fixed p ≥ 2 parallel rounds per unit of cost, disjoint normalizations for four units and free expansions. Its two bounds were Nᵢ+1 to a specialization, or Nᵢ+5 to Bʳ[xⱼ] together with Nⱼ+c < Nᵢ+r. For **every** p take a front i with mᵢ ≥ p. Use U_{mᵢ}(v), allowing all tags, as terminal, with depths e in whole fields and raw minimum b. By [that terminal calculation](protected-evaluations.md#slowing-the-rival) a chain in the older test costs at most c fields. The initial mᵢ unused binders give the estimate even with p replaced by mᵢ. That calculation also gives

    e(xᵢ) = 0,       b ≥ 5 + minⱼ(Nⱼ + e(xⱼ)),       e(S) = 1+b,

and excludes e(Y)+3 < b for any specialization. Include backs in the minimum. The direct print at i gives finite b. For l < i the choice of mᵢ transports any display on xₗ to S for at most one more field. Thus e(xₗ) ≥ b. All earlier fronts and all backs are excluded from the minimum giving the lower bound on b. So b ≥ Nᵢ+5.

The first older comparison would give e(Y) ≤ Nᵢ+1 and is impossible. In the second all r choices are old since c ≤ b. Thus r+e(xⱼ) ≤ c. If Nⱼ ≥ Nᵢ this contradicts Nⱼ+c < Nᵢ+r. Otherwise e(xⱼ) ≥ b, forcing r=0 and c=b, which also violates the strict inequality. The earlier test therefore fails at every p on this one operator. The proof concerns all allowable comparison chains, not just the displayed very slow unfoldings.

## 6. Two different uses of the same supplying events

Use Church pairs and let

    B₀ = λy z.(λx.y x) z,           K′ = λb.I,              W(q) = λv.q v,
    A₀ = (λu q.u (λt.u I W(q)) I I) B₀,
    X  = (λl.⟨l I,l K′⟩) A₀.

On path a first contract the x redex e inside B₀, giving λy z.y z. Under the pending l application, contract u, outer y,z, t, inner y,z, then I W(q). This gives λq.W(q) I. Contract the v redex f there. Finish to ⟨I,I⟩.

On d first copy A₀ into the two places and in both slots supply u,q, outer y,z. In the first slot fire the outer x, then t and the inner y,z. Reduce I x under the inner λx and I v in W(I). In the second slot fire t **inside** the outer λx, then inner y,z,x, I W(K′) and K′ v. This gives

    ⟨ ((λx.x) (λv.v)) I,     ((λx.λv.I) I) I ⟩.

In each slot e projects to the first step. The intervening steps of a have all been consumed on d. In particular I x crosses the inner x step on the left to I W(I), and the t application crosses the outer x step on the right to the corresponding application at I. Now f projects to the next step in both slots. Both arms give the same endpoint with the same ordered histories. Thus the same e ↝ f is realized by two consecutive identities and two consecutive unused binders. This works even giving e its own two symbols. In the [trace](../experiments/slow-targets/trace.py), numbering the d steps and then the four residual steps from one, the top-level symbols for e at f are R₆ R₂₂ A₂₂ on the identity side and R₂₃ R₁₉ A₁₉ on the dummy side. The unused binder at 23 supplies no A. Identifying the four copies with e gives the same R R A on both sides.

**Outstanding question.** To prove a finite count impossible in this family, can the minimizing input of §4 be replaced by one with a cheap path, preserving the inequality against the padding? A long chain in every proof from a particular spelling may use many distinct copies. A proof about their ordered words alone cannot assume they all pass an argument in the particular display. Conversely, to prove the intended two classes distinct by delay, one would need a way to rule out all unwanted solutions with these compulsory chains. The schedule in §5 merges the entire family it prints and still has infinitely many other solutions.
