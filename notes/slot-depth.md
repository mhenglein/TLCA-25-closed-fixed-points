# Slot prefixes at deep inputs

14 December 2026 · [A142](../research/approaches/A142.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7712073549) · [Lean](../formal/FrontierResearch/SlotDepth/Collision.lean) · [Checks](../reviews/A142.md)

## 1. A test for infinitely many fixed points

Take **any** closed untyped F. All equalities are β-conversions of finite terms, including terms with no normal form. Use capture-free substitution. A deep input belongs to every finite power image of F on closed terms. A doubly deep X has, for each n, a deep preimage P with Fⁿ P = X. Every periodic point is doubly deep.

Use an arbitrary unary context H. Write

    W = λu a b z.z(u u b a),       T(a,b) = W W a b,
    I = λx.x,      K a = λz.a,     L x = λz.z x.

A **slot** equals T(a,b) with a,b in the ambient variable scope. Say that a term reaches a **prefix** if it reduces to

    λz₁.z₁ (λz₂.z₂ ( … (λzᵣ.zᵣ T(a,b)) … ))                                (1)

for some r ≥ 0. The fields a,b can mention the local z's. If they are independent of those binders up to conversion, (1) is a slot because T unfolds to λz.z T(b,a).

**Theorem.** Suppose H X reaches a prefix at a doubly deep X. If F has finitely many closed fixed classes, H(Fᵏ x) reaches a prefix with x **free** at some k. Consequently H Y reaches a prefix at every deep Y. There are k,r such that for every j ≥ k, every i ≥ 2r and every term t, even open,

    H(Fʲ t) I … I     is a genuine slot, with i copies of I.

In fact a single collision among the [C012](../research/claims/C012.md) tagged candidates suffices for the open prefix. Thus a single failure at a deep Y proves pairwise inequivalence of the entire sequence of closed fixed points. See [Collision](../formal/FrontierResearch/SlotDepth/Collision.lean) and [Strip](../formal/FrontierResearch/SlotDepth/Strip.lean). There is no assumption on the normal forms, powers, injectivity or syntax of F.

For **genuine** slots at fixed X,Y, the exact additional issue is the erasure of one variable (§3). If a binary context loses its second parameter at X but retains it at Y, there is a severe nesting requirement under finite count (§4). Section 5 gives examples and limitations. [Q001](../research/questions/Q001.md) remains open.

## 2. Cutting and overlaying two computations

Write Sᵢ for the literal [tagged solution](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear) of F. Its seed Rᵢ is the self-application of a closed normal half with three leading abstractions. It unfolds to λp y.y Sᵢ. Use the forward decoder and normal program code of that construction.

**Cut.** If G(Sᵢ) is a slot, G(Fᵐ x) is a slot for some m with x free. The same holds with reaching a prefix in both places. Conversely either open test at any m implies the corresponding test at every deep point by substitution. In particular testing any one tag suffices for all tags, even without a collision.

For a genuine slot join the conversion, then finish the pending arguments of [the slot shape](../formal/FrontierResearch/Slots.lean). This gives (1) with fields independent of the surrounding binders. For the prefix test use its given reduction. Track the original seed through this finite reduction, with a generation on each copy. It can occur in a field. It cannot cover a variable-headed layer, a proper initial application of the raw slot or a W. Indeed each W is normal, and the two halves of the redex W W have four leading abstractions each, distinguishing them from the seed halves.

In the [finite replay](../formal/FrontierResearch/BohmSeed.lean) replace remaining marked seeds by their prescribed finite unfoldings with a free bottom. All changes are inside the two fields. No new dependence on an enclosing binder arises in the genuine case. The substituted terms are weakened from outside those binders, and the marked seeds they replace were closed. The starting call then equals an open power by [Cut.power](../formal/FrontierResearch/OpenProbe/Cut.lean). No bound on how many marks may occur inside the fields is needed. See [Carry](../formal/FrontierResearch/SlotDepth/Carry.lean) for genuine slots and [Depth](../formal/FrontierResearch/SlotDepth/Depth.lean) for prefixes.

**Two axes.** A collision Sᵢ = Sⱼ = U at distinct indices gives n ≥ 1 and M with

    M(t,U) = Fⁿ t = M(U,t)     for every closed t.

Choose deep P with Fⁿ P = X. Cut separately at H M(P,U) and H M(U,P), both equal to H X. By substitution increase to a common m. Take t with Fᵐ t = P. Then

    N(x,y) = H M(Fᵐ x,Fᵐ y)

reaches a prefix when x alone is replaced by t and also when y alone is replaced by t.

**Removing the two substitutions.** A [mask](../formal/FrontierResearch/BohmView.lean) for x can hide any x-headed spine and otherwise preserves constructors. Pull the reduction of one instance through its mask to an open reduction. Push the other mask along that reduction. Its image still reaches a prefix. Pull a reduction to that prefix and push the first mask again. At the resulting common open term one image has form (1), and the other is a reduct of that form.

[Frame](../formal/FrontierResearch/SlotDepth/Frame.lean) verifies closure under conversion. A reduct retains the variable-headed layers and may have pending applications at the final slot. Finish these to regain (1). [Arches](../formal/FrontierResearch/SlotDepth/Arches.lean) and [Meet](../formal/FrontierResearch/SlotDepth/Meet.lean) read the open term by induction on the finished image.

* A hidden x-head would remain visible under the y-mask, and conversely. At a layer both images must show an abstraction with the same bound head, so descend into its argument. Keep the binder in scope.
* At W W a b the first image has three arguments after W. The other image must have all three too, excluding every pending form. In each copy of W the two masks have the same closed image. The open subterm must be literally W by induction through its syntax, since neither exceptional head can be hidden from both masks.

Thus N reaches a prefix openly. Set x = Ω and y = U. Fixedness of U and the **closed** axis suffice to obtain a prefix at H(Fᵐ⁺ⁿ Ω). Substitute a free variable for the Ω input by lifting this reduction. Ω is rigid, cannot supply a binder and cannot occupy any required piece of the prefix skeleton, so the lift preserves the prefix. This last step avoids inferring an open equation from closed agreement.

Applying I removes one layer, filling the bound variable with I. Once the raw slot is reached each further I just swaps the fields. Round the threshold up to an even number and substitute further powers.

## 3. The remaining erasure question

For closed X,Y compare these two statements.

1. Every H with H X a slot also has H Y a slot.
2. For every binary context G, if G(X,z) with z free has a closed representative, so does G(Y,z). The two closed values need not agree.

**Equivalence.** The first implies the second without assumptions. The converse holds for fixed points of F as soon as two different tags collide. In particular, under finite count they are equivalent.

For the first implication use

    H x = λz.z T(G(x,z),I).

This is a slot exactly when G(x,z) has a closed representative. To see necessity, unfold a proposed equal slot once, cancel the outer abstraction by application to a fresh variable and cancel the inert variable at the head. [Slot recovery](../formal/FrontierResearch/Slots.lean) gives a closed representative in the first field. Sufficiency follows by folding one layer.

For the converse take H X a slot and use the open prefix for H(Fᵏ x) from §2. At x = X the result equals H X. Unfold a slot and cancel one layer at a time. Thus **both** final fields become equal to closed terms, simultaneously losing all local variables. Condition 2 transfers this to Y. Indeed identify the local variables with one fresh z. If the identified term has a closed representative, reduce to a closed term and lift the reduction back through that renaming. Renaming free variables creates no redex. A free occurrence remaining before identification would still be free afterwards. The lifted endpoint is therefore closed. This also works with no local variables. Fold the layers back at Y and use Fᵏ Y = Y. These arguments are [Erase](../formal/FrontierResearch/SlotDepth/Erase.lean), [Ground](../formal/FrontierResearch/SlotDepth/Ground.lean) and [Transfer](../formal/FrontierResearch/SlotDepth/Transfer.lean).

**A minimum at each tag.** Without assuming any collision, G(Sᵢ,z) can lose z for some i iff G(Y,z) can lose z for every deep Y. Apply the cut for genuine slots to the displayed H. More generally, if H X is a slot and H Y is not at a deep Y, no tag can equal X. Under finite count a failure between fixed points gives one G losing z at X and retaining it at Y and at **every** tag.

## 4. Every retained occurrence under arbitrarily many literal calls

The following strengthening is an **ordinary proof**. Suppose the fixed count is finite and G(X,z) loses z at a fixed X while G(Y,z) retains z at some deep Y. All closed Sᵢ have a common class U by [the parameter argument](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear). Section 3 shows that G(U,z) retains z.

Fix any finite list of indices, allowing repetitions. Every reduct of G(U,z) has a further reduct where **every** free occurrence of z lies inside an argument of a literal Sᵢ-headed application for each index on the list. Count separate enclosing applications for repeated entries. They are nested along the occurrence path, in an order that may vary. In particular, the minimum number of right-child edges to a free z can be made arbitrarily large beyond any reduct.

Here are details ensuring that the enclosing calls can be required in an actual reduct. Write

    A(t) = λp y.y t,    ℓᵢ(r) = A(r eᵢ Run Code),    Rᵢ → ℓᵢ(Rᵢ) = A(Sᵢ),

where eᵢ is the normal tag and Run, Code are the decoder and the normal program code. The last equality is literal up to bound names. For a fixed X, ℓᵢ(A(X)) = A(X) by decoding and fixedness.

1. For a nonempty list use a binary tree formed with M of §2 and the corresponding Sᵢ at the leaves. All leaves give U, and changing any one to X gives X, by induction up the tree. Insert the tree in G with z free. Mark the initial Rᵢ at each leaf with a separate colour. Join the result to the prescribed reduct of G(U,z). By [A048 propagation](duplication-groups.md#1-which-sites-count-together), at the join we have a term in z and separate colour variables whose substitution by their seeds gives the literal join. Indeed an outside contraction copies or erases the marks as usual. A contraction of an entire marked seed replaces that occurrence r by ℓᵢ(r). There is no reduction properly inside the normal halves. This works under binders with fresh names and with z kept free. It preserves up to β the alternative reading replacing any one colour throughout by A(X) while leaving all other colours at their original seeds. Thus each such reading admits a finite reduction losing z.
2. For each colour choose one of those erasing histories. In it track the remaining colours by generation. Choose d larger than every generation reached in the finitely many histories. In the common template put ℓᵢ iterated d times on A(xᵢ) at each site of colour i, with **one fresh xᵢ per colour** even for repeated indices. Call the result B. When xᵢ = X the changed sites of that colour equal A(X) up to β. On every other colour the finite history replays using d−h iterations at generation h. A marked unfolding is respected by one unfolding of this finite description. The new bottoms have no z, so the endpoint still omits z. By confluence B[X/xᵢ] therefore has a reduction losing z. The other x's may remain free.
3. Pull these reductions through the individual masks for the x's. Join the finitely many open reducts and push the masks to their common reduct B′. For each colour the image still omits z. A free occurrence of z in B′ must therefore be hidden in an xᵢ-headed spine for every colour. It lies in an argument since its name differs from xᵢ. Distinct heads give distinct enclosing applications.
4. Restore xᵢ = Sᵢ simultaneously. At each original marked seed the initial substitution in B now gives d+1 forward unfoldings of that seed. Follow by the restored reduction B →* B′. No surrounding application has to be contracted in this final substitution. It gives the claimed literal calls. They introduce no free z. At least one free z still occurs, since G(U,z) cannot lose it.

The empty list imposes no requirement. The protection is **cofinal**. A literal call may unfold immediately at the next step. The argument does not give a finite bound or a contradiction for arbitrary F.

## 5. Boundary checks

**Equal axes alone.** Let J x = λz.x z, M(x,y) = λz.x(y z), X = K I and Y = I. Then J² = J openly, both X and Y are fixed and M(x,I) = J x = M(I,x) openly. For G(x,z) = x z the context H from §3 gives a genuine slot at X. Both lines H M(X,t) and H M(t,X) are genuine slots since those compositions are constant functions before applying H. Yet H Y reaches (1) and is not a slot, since G(Y,z) = z. All closed abstractions are fixed by J, giving infinitely many classes. See [Axes](../formal/FrontierResearch/SlotDepth/Axes.lean). No canonical tag collision is asserted.

**The same visible tree.** Put D = λd a z.z(d d a) and B(a) = D D a. Both B(b) and T(a,a) unroll to λz.z applied to themselves. Both are fixed by L. But B(b) never reaches (1), for any b. The one-field shapes end in a raw two-argument application after D, a single pending binder or a further layer. They cannot meet the required three-argument stop. [Single](../formal/FrontierResearch/SlotDepth/Single.lean) checks this against arbitrary reductions. Thus any closed F fixing one of each kind has infinitely many distinct fixed classes by §1, even though the two observations have the same infinite head tree.

**Comparison with A137, ordinary proof.** The last example can be made to pass the [independent filling test](finite-sections.md#6-one-open-term-before-choosing-the-observer) at both of these points for F = L. Use the term J₀(z) of [A137 §5](finite-sections.md#5-ten-positions-and-arbitrary-closed-fillings) with constant closed value and exactly one free z in every reduct. Put p(z) = Ω(J₀(z)). Use T(p(z),p(z)) and B(p(z)) as the open terms for their respective specializations at I.

For any H, track the entire supplied block in a reduction. An inside contraction retains a shape with both fields reduced independently, or with its one field reduced in B. In either case every residual field still carries z. A crossing contraction when a block supplies a binder passes the remaining tail block to the argument, interchanging the fields in T. All other contractions copy or erase blocks by substitution. Accordingly every free z is in a separate copy of the inert field, so changing individual occurrences to arbitrary closed terms preserves the chosen value up to β. These statements include pending applications, where fields travel as arguments or as the substituted copies at the displayed positions of the template.

If the observed term ever lost z, no block would remain. Replay that finite reduction starting with Lᵐ t in place of the supplied block, for arbitrary closed t and m greater than the total number of crossings. Ignore internal steps of marked blocks. At each crossing unfold one L to pass the remaining power to the argument. The endpoint is unchanged since all blocks disappear. Thus H is constant after that power, contrary to variation. This proves the comparison for every varying H. It does not assert that all other deep points of L pass A137.

## 6. What remains

Can the protection in §4 occur for different fixed points of a finite-count operator? Even excluding it would leave the case where every fixed point passes exactly the same erasure tests. In particular, [A141](evaluation-in-slots.md#3-what-one-slot-input-forces) sends a genuine slot observation at one slot to genuine slot observations at **all** slots. Hence §3 gives mutual preservation of erasure on any two slots. The [A118](finite-interpolation.md#1-result) anchor pair survives this necessity test. No operator with exactly two closed fixed classes or proof excluding finite counts above one has been obtained.
