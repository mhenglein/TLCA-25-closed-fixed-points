# A choice made at the unknown solution

29 December 2026 · [Plan](selector-plan.md) · [Lean fragment](Sail9.md) · [Limits](selector-limits.md) · [Replay](selector-replay.md) · [Review](../../reviews/moves28/selector.md)

All equalities between terms below mean β-convertibility unless a reduction or a syntactic identity is specified. We use no η rule. All parameters are closed except at explicit binders.

## The exact fixed-point test

Take L(z,a,x) to be the literal [fresh-link list](fresh.md) with fields I, I, λ_.z, a and initial value x. It links the printed values a and z. Write Ω = (λr.r r)(λr.r r). Define

```text
W(z,y) = λa.Ω a L(z,a,y)      P(z) = λa.Ω a L(z,a,a)
F X    = W(z,h X)            T y  = h (W(z,y)).
```

Assume h is a closed term with X (h X) = h X on every closed X. Choose z with h(P(z)) = z. We first use only these assumptions. W(z,z) = P(z) by the link under the binder, so T z = z. By [wrapKernel](Fresh12.md), W(z,–) is injective on β-classes. The following three conclusions are for this same h,z.

* T is injective on all closed classes.
* T x is fixed by P(z) exactly when T x = x. Equivalently Fix(T) = Fix(P(z)) ∩ Image(T).
* W(z,–) and X ↦ h X restrict to inverse bijections between Fix(T) and Fix(F). In particular P(z) is fixed by F.

To see the last assertion directly, a fixed X equals W(z,h X), hence T(h X) = h X. Conversely T y = y gives F(W(z,y)) = W(z,y). This argument uses β-congruence of application. It needs no assumption that one can recognize the fixed points.

For the first two assertions, let t be fixed by W(z,x) and W(z,y). Cancelling the rigid Ω head gives L(z,t,x) = L(z,t,y). At a finite common reduct the two-list lemma reads the old x either at the old y or at one of the printed endpoints, each β-equal to z or t. Read the other way as well. If x and y differ, their unordered pair must be {z,t}. This is `common`.

If T x = T y = t, the selector law supplies the two fixed-point equations. In the exceptional pair one input is z, whence t = T z = z, eliminating the exception. If t = T x is P(z)-fixed, it is also W(z,t)-fixed since W(z,t) t = P(z) t. Apply the same comparison to x and t. Either x = t or x = z, in which case t = T z = z again. Conversely T x = x implies P(z) x = W(z,x) x = x. These implications also prove the intersection claim by taking a preimage. See `uniqueRow`, `selected`, `intersection` and `selectors`.

## A closed injection for Curry

Specialize h to λf.(λr.f (r r))(λr.f (r r)). Put

```text
D(z,y) = λr.Ω (r r) L(z,r r,y)
C(z,y) = D(z,y) D(z,y)
R      = λr t.C(r r t,r r t)
Z      = R R I
Q      = λr t.C(Z,r r t)
V(x)   = Q Q ⟨I,x⟩                ⟨s,t⟩ = λp.p s t.
```

For all z,y, T y = C(z,y) by reducing under both lambdas. Z reduces by two head steps to C(Z,Z), which gives the required h(P(Z)) = Z. Each V(x) reduces by two head steps to C(Z,V(x)), hence T(V(x)) = V(x). Thus x ↦ W(Z,V(x)) is a closed supplier of solutions to F. The supplier is `courier`. The remaining work is to prove it is injective and misses P(Z).

## Reading a finite common reduct

For y = Z let the tag be I, and for y = V(s) let it be ⟨I,s⟩. Suppose V(x) and y reduce to one syntactically identical r. We prove that the tags agree by descent on the number of application nodes of r. A variable contributes zero, and a lambda contributes the count of its body.

The weak-head factorization used by `pieces` allows full parallel reduction everywhere. At each side it gives one of these forms.

1. The last tag is still an argument. The prefix applied to Ω is β-equal to Ω m l with m itself β-equal to Ω with two arguments. This follows by supplying Ω to R R or Q Q and unfolding C.
2. The tag was consumed, but the root of C(Z,y) can still be left waiting. The prefix is a reduct of D(Z,y), so it is a lambda. Applied to Ω it gives Ω (Ω Ω) l.
3. The root was used. The result is Ω b p with p a reduct of L(Z,C(Z,y),y).

Stages 1 and 2 cannot coincide. Cancelling Ω would identify m with Ω Ω, which has only one argument beyond Ω. Stages 1 and 3 cannot coincide either. Applying the common prefix to Ω in stage 3 produces Ω b Ω, while the last argument in stage 1 is a list, a lambda. Stages 2 and 3 have a lambda versus an application as prefix. If both sides are at stage 1, the common last argument already gives equality of the tags.

At stage 3 compare the common list p. At stage 2 use the common lambda prefix, open its body at I and cancel the Ω head. This gives a common list for the two terms L(Z,I I,V(x)) and L(Z,I I,y). Opening at I preserves the application count, so even here the common list is strictly smaller than r. This step uses the exact reduct, without replacing the size bound by a bound on a β-equivalent term.

The two-list comparison now gives a still smaller common reduct of V(x) with the old y or a literal printed on the right. The literal is an identity applied to an identity iterate of b, or an identity applied to (λ_.Z) on such an iterate. Here b is C(Z,y) in stage 3 or I I in stage 2. A pending identity or constant cannot contribute a spurious match. At stage 1 its last argument would have to equal the box ⟨I,x⟩, impossible for an iterate of b, Z or their indicated wrappers. Each reduces up to β to I or to Ω with two arguments. At the other stages the prefix distinguishes I and Ω as inputs and does not send Ω to Ω, excluding both pending operators. See `clearEndpoint`, `clean`, `cleanHold` and `peelLiteral`.

Consequently the **same smaller endpoint** is reached from b or Z. If b = C(Z,y), descend with y, which reduces to it. If b is I I, a match would equate V(x) with I, impossible by its Ω head. For Z descend with the start tag I. That would identify ⟨I,x⟩ and I, which are separated by the first projection. This completes the recursion in `uniqueTag`. For y = V(s), project the second fields of the equal tags to get x = s.

Thus Z is outside the image of V and the witnesses W(Z,V(x)) are pairwise separated modulo β with precisely the kernel of x. The repository's distinct witness sequence gives `Infinite test` in `many`. A lower bound suffices for infinitude. No coverage of Fix(F) by these witnesses is asserted. The syntax of Curry enters the proof at C and its intermediate prefix. [The next question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8168891656) asks whether that dependence can be removed.
