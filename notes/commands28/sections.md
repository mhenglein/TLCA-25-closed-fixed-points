# Infinitely many lifts can escape every global section

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8148201952) · [Earlier projection](feedback.md) · [Final Lean theorem](Together.md)

## Result

There are closed C,H,V,k in pure λβ, with the exact fixed-frame classifier law and the feedback equation, such that

* every old fixed class at V k lifts to exactly one H-fixed class,
* both sets of fixed classes are countably infinite, and
* the values at k of **all** closed sections valid at every parameter form a singleton.

In particular, excluding a given value by every such selection procedure need not exclude it from the actual fixed set. Even infinitely many distinct values can be missed by all those procedures at the same marker. The example uses an injective wrapper of the classifier. It does not assert that this happens with the unwrapped literal list at its own marker.

All variables representing terms below are closed. Use Church pairs ⟨x,y⟩ with projections L,R. The notation C(h,x) means curried application here. Equality of values means β-conversion only.

## Which hypotheses are required?

In the earlier calculation

    H X = ⟨V (R X) (L X), C(H,X)⟩,                         (1)
    C(h,x) = C(g,y) iff (h = g and x = y) or (h x = x and g y = y),
    k = C(I,I),

any fixed X equals ⟨z,k⟩ for a unique class z fixed by V k. A global section is a closed f with V w (f w) = f w for every closed w. For any V, one exists by taking a fixed point of λq w.V w (q w). The same construction applied to λw.C(H,⟨f w,w⟩) gives a parameter t. Then (1) fixes ⟨f t,t⟩, so t = k. In fact to perform this last step f only has to satisfy its section equation at outputs of C, since t is one of those outputs. One can restrict even to outputs at the chosen H. The [curried tests](../../reviews/commands28/sections.md) record the exact guard needed in a separate diagonal argument.

## An exact classifier with a prescribed first coordinate

Use [ClosedChoices.Main.pointwise](../../formal/FrontierResearch/ClosedChoices/Main.lean). It gives a closed F with infinitely many pairwise inequivalent closed fixed values uᵢ. Let d = Stages.Y F, also fixed. If a closed g has g ρ eventually periodic under ρ for every closed operator ρ, then g F = d. Only the case of actual fixed points is needed below.

Take the accepted packet classifier J of [JointImages.Test](../../formal/FrontierResearch/JointImages/Test.lean). For the constant tag base the auxiliary test always succeeds, so J(raw base h x) identifies exactly equal frames and pairs of fixed frames. Write

    c₀ = J(raw base I I),
    C(h,x) = ⟨F,J(raw base h x)⟩,       k = ⟨F,c₀⟩,
    V w z = (L w) z.

The first component of C is constant and the second has exactly the required kernel. Both directions follow by projection and pair congruence. Tie (1) by self-application to the abstraction on its displayed right side, with a formal H parameter. In particular H is a closed term. The row V k has exactly the fixed classes of F.

## Every value survives

Given any z fixed by F, use self-application to obtain

    w = C(H,⟨z,w⟩).

By the first coordinate of C, L w = F. Substitution in (1) gives H ⟨z,w⟩ = ⟨F z,w⟩ = ⟨z,w⟩. Now the marker law gives w = k. This deals with each old z individually. In the converse direction the projection argument applies to **all closed inputs**, including arbitrary non-pair syntax. Hence

    S(H) = {⟨z,k⟩ | F z = z}.

The displayed values are separated by L, and the count follows from the sequence uᵢ and countability of finite syntax.

## Only one value is a global choice

Given a global section f, form the closed term

    g = λρ.f ⟨ρ,c₀⟩.

Its section equation gives ρ (g ρ) = g ρ for every closed ρ. The quoted choice theorem now forces f k = g F = d. Existence of a global section gives equality of the attainable set to {d}, not just inclusion.

For each i, take u₂ᵢ unless it equals d, in which case take u₂ᵢ₊₁. Each chosen value is distinct from d and values chosen for different i are inequivalent. They all lift, and none is selected by any closed global section. The case split in this enumeration is classical. It does not require a closed procedure deciding β-equality.

At the same time the constant program λw.z **is** a valid section on the image of C for every fixed z of F. The proof of uniqueness of global choices used ⟨ρ,c₀⟩ for arbitrary ρ and cannot be restricted that way. This distinction motivates the [next test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8148201952).

## Verification and limits

[The first calculation](FirstFamily.md) tested V w z = w z with an arbitrary marker. [The independent wrapper](ExactFamily.md) replaces the marker with a genuine classifier output. Its initial existence statement quantifies over V, and its separate lift proof uses the displayed readApply. [The combined theorem](Together.md) ties the same terms together explicitly. It builds H, proves its equation and the exact fixed-class equivalence and excludes selection for a separated sequence. The elementary section-existence and sufficient-lift arguments are in [the selector](Selector.md) and [the diagonal check](Selection.md). The latter uses a classifier on one pair rather than two curried inputs, which are interconvertible here by projection and pairing on actual input pairs.

The result gives an exact infinite count for this operator. It neither supplies a missed lift nor rules out a finite count for some other operator. [Q001](../../research/questions/Q001.md) remains open.
