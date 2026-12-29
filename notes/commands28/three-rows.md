# Three comparison rows have one fixed class each

28 December 2026 · [Section trials](../../reviews/commands28/sections.md) · [Plan](diagonal-plan.md) · [Verification](inert-replay.md)

All equalities between terms below mean β-conversion on finite closed terms. Let M be any closed binary term such that M(t,t) = a for every t. Consider the three programs

    V₀(w,z) = M(w,z),
    V₁(w,z) = M(w,M(z,w)),
    V₂(w,z) = M(M(w,z),z).

**Result.** Each Vᵢ(a,–) has exactly one fixed class, a, with no restriction on how the proposed solution is obtained. For the [feedback operator](feedback.md) take M(w,z) = C(⟨const w,z⟩) and marker a, where the classifier C maps every fixed frame to a. Each corresponding H has exactly one fixed class, ⟨a,a⟩.

This is an application of an older, stronger [constant-diagonal theorem](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/switch-perturbation.md#3-simultaneous-tests). In that theorem the two inputs to the outer operation may be any closed programs agreeing at a. It addresses all periods. The proof here for these three rows is elementary, has a direct Lean check and gives a useful explicit test when the diagonal is no longer constant.

## Two calls in opposite orders

Suppose M(a,b) = b. Write P for a pairing program with projections L,R, so L(P x y) = x and R(P x y) = y. For any w let g_w be obtained by ordinary self-application with the equation

    g_w(x,y) = M(M(L w,g_w(y,x)), M(L x,R x)).

One closed program provides these g_w as w varies. Take A = P a b. By another self-application choose w satisfying

    w = P (g_w(w,A)) (g_w(A,w)).

Let p and q be these last two calls in order. Then L w = p and R w = q. Hence

    p = M(M(p,q),M(p,q)) = a,
    q = M(M(p,p),M(a,b)) = M(a,b) = b.

Now w = A follows from the actual equation w = P p q and congruence. Equality of projections alone would not justify this step on arbitrary terms. The two calls agree at w = A, so a = p = q = b. [Closed terms and proof](Swap.md). The argument uses the swap idea from [symmetric pins](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/symmetric-pins.md) with the combinator notation from its [check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/reviews/symmetric-pins.md).

For V₁ replace M in this argument by the binary operation

    B(x,y) = M(a,M(y,x)).

Its diagonal is a and B(a,b) = V₁(a,b). For V₂ take instead

    B(x,y) = M(M(a,y), M(M(x,y),y)).

On the diagonal both arguments of the outer M coincide. At (a,b), if V₂(a,b) = b, then B(a,b) = M(M(a,b),b) = b. All three rows fix a directly. Also, if G(a) = x and G(M(x,y)) = y for some closed G then x = y, by applying the first argument to G ∘ M with marker x. [Nested forms and decoder](Variants.md).

For feedback, the fixed-frame collapse hypothesis gives the required diagonal by (const w) w = w. Every fixed X has the form ⟨z,a⟩ with Vᵢ(a,z) = z by the [projection calculation](Shape.md). Thus X = ⟨a,a⟩. Ordinary self-application supplies a fixed X for H, giving the reverse direction too. [Both counts in one check](Counts.md). No exactness assertion about C off the fixed frames is needed.

## Cross-check by distance

Fix b ≠ a. Apply [rational paths](../resolution/rational-paths.md) to the two classes a,b with η = 1/8, so there is an application-compatible pseudometric d with 7/8 ≤ d(a,b) ≤ 1 and approximate midpoints at finite distance. Comparing M(x,y) with M(t,t) at such a midpoint t gives

    d(a,M(x,y)) ≤ d(x,y)/2.

Indeed both input distances can be made smaller than d(x,y)/2 + ε, and the maximum bounds the output distance. Let ε decrease to zero. With D = d(a,b) this gives bounds D/2, D/4 and 3D/4 for the distances from a of the three outputs. In the last estimate d(M(a,b),b) ≤ D/2 + D. Each bound is strictly below D. [Review and scope](../../reviews/commands28/three-rows.md).

For the proposed cyclic extension pack the whole vector X and the constant vector A in nested Church pairs with a common final entry. If they differ, apply the same two-point statement to X,A. The distance r between these two vectors is the maximum of the coordinate distances by projections in one direction and the pairing program in the other. In particular every coordinate distance is finite and r > 0. For a finite graph whose vertices are a or Mᵢ(xⱼ,xₗ) with each Mᵢ(t,t) = a, a vertex at maximum radius r forces **both** children at radius r. Indeed its radius is at most the average of theirs by the triangle inequality and the midpoint bound. If every vertex has even one path to a constant this is impossible. No metric on a larger list with all distances assumed finite is used.

The project already has a [stronger argument](../route-c-closed-cuts.md#why-a-single-infinite-unfolding-can-be-misleading) for finite graphs. Pack two vectors of children and apply the constant-diagonal theorem with the maps taking the respective child coordinates of X. These agree at A, even with no paths to a constant. For a constant slot just use constant a in the output vector. Stop the distance extension here. The absence of a path is a limitation of that calculation, not evidence for a λ counterexample.

## What changes with a nonconstant diagonal?

The swap only uses two diagonal values. For D(t) = M(t,t) with D(a) = a, a second b fixed by M(a,–) implies D(M(p,q)) ≠ a, with p,q above. Otherwise p = a and q = b follow exactly as before. [The next question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8149807644) concerns applying the test to powers and whole backward histories. Uniqueness of a fixed diagonal alone does not supply the two diagonal evaluations.
