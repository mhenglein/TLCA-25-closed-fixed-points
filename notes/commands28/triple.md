# Counting the proposed three-constant wrapper

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8149205761) · [Initial check](Own.md) · [Correction and proof](TripleCount.md) · [Replay](row-replay.md)

The target was a closed V with a unique diagonal fixed class a and a further class b fixed by V(a,–). Here is a failed attempt with complete counts. Every term below is closed. Equality is β. Write K u = λx.u with x fresh. Use ordinary Church pairing with projections L and Q.

## Initial tests and corrections

The initial pair P r = ⟨K,r⟩ has P r (P q) = (K K) q r. This is only an identity on these particular arguments. The second test used

    C(u,y) = ⟨K³ u,y⟩,              V(x,y) = C(F(x y),y),
    D(x) = V(x,x),                  H_c(y) = C(c,y)

for an arbitrary closed F. The useful identity is

    C(u,x) C(v,y) = u.                                                     (1)

Expand both pairs to get (K³ u)(K³ v) y x. The original reasoning suggested that if a = C(c,a), then a b = c for **every** b. This is false. For b = K(K t) we get a b = t for arbitrary t. Equation (1) applies when the right operand is also of the displayed shape. That is sufficient below.

A separate mismatch appears upon reading [the preliminary declaration](Own.md) `tripleDiagonal`. Its target has (F x) x, whereas the intended V uses F(x x). These are different applications. The attempted instantiation failed. The [corrected proof](TripleCount.md) obtains the required equality directly and includes both directions of the restricted count. The original [affine calculation](AffineP.md) checks the syntax condition on H_c for c = λy.y I I. It was never a uniqueness proof.

## All solutions

Every D-fixed x has the displayed shape and satisfies

    x x = F(x x),             x = H_(x x)(x).

Conversely if F c = c and H_c x = x then x x = c by (1), so D x = x. Thus the full diagonal fixed set is the disjoint union of the fixed sets of H_c over all c fixed by F. The index c is recovered by x x.

For a fixed by D, put c = a a. Every solution of V(a,b) = b has the required right-hand shape, so a b = c. Then V(a,b) = H_c b. Conversely any solution H_c b = b has the same shape, again giving a b = c and V(a,b) = b. Therefore

    S(V(a,–)) = S(H_c) = {b ∈ S(D) | b b = a a}.

In particular the sets for the row and diagonal coincide when F has a unique fixed class.

## An infinite supply without an affine restriction

For any c whatsoever the last projection satisfies Q(H_c y) = y, so [C012](../../research/claims/C012.md) already implies infinitely many fixed classes. The same shortcut works on D and V(a,–) directly, even if a is arbitrary. In fact a closed program y ↦ ⟨G y,y⟩ always has this left inverse.

For an independent check [the direct proof](TripleCount.md) uses [Shorten](../../formal/FrontierResearch/Shorten.lean). A common reduct of C(u,x) and C(v,y) keeps the binder and the bound head with its two arguments. The second arguments give a common reduct of x and y strictly smaller in node count. Apply the shortening criterion to H_c. Ordinary self-application produces c fixed by F, so the resulting infinite sequence works for D. At a fixed a the sequence for c = a a works for V(a,–). Both full sets are countably infinite by finite syntax. There is no assumption about the behavior inside the first field.

The reason to stop this attempt is the last projection, which survives all changes of the first field. Any further wrapper aimed at a unique diagonal must address the loss of that global recovery, in addition to the existence and coverage of the proposed solutions.

## A genuine control on the two different notions of return

Take instead U(x,y) = C(x,y) and G x = U(x,x). Take a = point(G). The row U(a,–) is H_a, so it has infinitely many fixed classes. Choose one b distinct from a. Then **no positive power of G fixes b**. Indeed Q b = b and Q(G x) = x, so a period would imply G b = b by repeatedly projecting. But then b = C(b,b) = C(a,b). Applying both to b and using (1) gives b = a. [Lean check](OffDiagonal.md) packages actual closed U,G,a,b and excludes every positive period.

In particular the [four-step proof](four-step.md) cannot justify reuse of a two-anchor lemma simply by claiming the diagonal power also fixes b. The present example has infinitely many G-fixed classes by [C012](../../research/claims/C012.md). It does not answer the question under uniqueness.
