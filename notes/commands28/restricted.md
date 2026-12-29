# All lifts survive while two actual parameters already defeat selection

28 December 2026 · [Question and revised test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8149710470) · [Uniform bound](zeros.md) · [Lean statement](Installed.md)

## Result

There are closed C,H,V and k, with C an **exact** classifier of fixed frames, such that every old fixed class at V k lifts to exactly one H-fixed class, yet even testing a section on two parameters from the **same H row** misses infinitely many such classes. We can hold the proposed first coordinate constant, change only its tail, and use tails that are themselves genuine classifier outputs. One extra tail works simultaneously for the whole family.

As before all equations are on closed terms modulo β. Write ⟨x,y⟩ for a Church pair and L,R for the projections. A fixed frame is a pair (h,x) with h x = x. Take an exact classifier J from [the previous construction](ExactFamily.md) so

    J(h,x) = J(g,y) iff (h = g and x = y) or (h x = x and g y = y).

Let Ω = (λx.x x)(λx.x x). Put

    B(h,x) = Ω (J(h,x)),
    A(h,x) = B(const(R(h x)), R x),
    u = B(I,I),                      k = ⟨u,u⟩,
    C(h,x) = ⟨A(h,x),B(h,x)⟩,
    V(w,z) = (L w) z,
    H X = ⟨V(R X,L X), C(H,X)⟩.

Use ordinary self-application for H after J,C,V have been chosen. C is curried in h,x. All A and B values are zeros. Cancelling the common operator Ω shows B has the same exact kernel as J. In particular

    B(h,x) = u iff h x = x,
    A(h,x) = u iff R(h x) = R x.                                         (1)

If both frames are fixed both C outputs equal k. Conversely a C equality gives a B equality by projection. Equal input frames give equal outputs by congruence. This verifies exactness even at arguments that are not pairs.

## Coverage of all solutions

For any H-fixed X, C(H,X) = k. Its equation forces X = ⟨z,k⟩ with u z = z by projection. Conversely fix **any** z with u z = z. Take a closed solution

    w = C(H,⟨z,w⟩)                                                     (2)

by self-application on w. With X = ⟨z,w⟩ we have R(H X) = w = R X. By (1), L w = u. Hence H X = ⟨u z,w⟩ = X. This forces w = k. Thus

    H X = X iff there is z with u z = z and X = ⟨z,k⟩.

The equivalence is between classes, and the lift is injective by L. Both counts are exactly countably infinite by [the explicit separated sequence](zeros.md) for u and the countability of finite syntax.

## A sharp distinction at every other tail

For any such z and every closed t put P(z,t) = C(H,⟨z,t⟩). Then

    L P(z,t) = u iff t = k.                                              (3)

Indeed the left side means exactly (2) with t in place of w by (1). We just showed that any such t is k. The converse follows from the actual lift. In particular P(z,k) = k. There is a specific other tail t₀ = C(H,Ω). If t₀ = k, then H Ω = Ω by (1). But H Ω is a pair and Ω has no abstraction reduct.

Use the separated Xᵢ for u from the normal construction. None equals u since u has the form Ω applied to an argument. For every closed s with s k = Xᵢ there is n such that for every closed t and y

    s P(Xᵢ,t) = (L P(Xᵢ,t))ⁿ⁺¹ y     implies     t = k.                 (4)

Apply [the simultaneous bound](zeros.md#what-survives-changing-an-input) to s ⟨u,u⟩, editing **both** displayed u occurrences into the actual two zero coordinates of P. The bound forces L P = u, so use (3). In particular s cannot be a section at P(Xᵢ,t₀). Being a section would give the forbidden power equality by iterating the fixed equation. The same applies to a promise of membership in all images of the successive powers.

These are two tests at k and P(Xᵢ,t₀) for the particular proposed Xᵢ. For a fixed i both parameter values lie in the chosen H row and arise even with the first coordinate held at Xᵢ and the tail varying over the classifier image. The second parameter may depend on i. If the **same two parameters** are required for every i, take k and P(X₀,t₀). Its first coordinate differs from u by (3). The simultaneous bound uses only that distinction and the zero shape and thus excludes every Xᵢ. It is unnecessary in this version to identify the first coordinate of the input frame with the proposed value.

## Which condition is still sufficient?

In [the initial lift argument](sections.md) a section only needed to work at solutions of w = C(H,⟨s w,w⟩). This is much weaker than correct selection on every parameter in the image. In the present example, for each fixed z the constant s w = z works on that smallest set of parameters, which is exactly {k} by (2). The construction therefore gives no missing lift. It rules out a stronger necessary condition. It also shows why the feedback of the second projection alone preserves every old class. The next question is what happens when the test depends on the other coordinate as well.
