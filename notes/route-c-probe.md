# When the closed probe can and cannot generate solutions

20 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7887347182)
· [Target](route-c-rooted.md#one-closed-probe-that-would-produce-new-f-solutions)

**The proposed generator is strictly stronger than infinitude.** Two
operators of the form Ω C Ω W have opposite behaviour. For one, every
entry admits both tests, with an explicit construction. For the other,
even the first test forces the old answer. Both operators and all their
solutions have no abstraction reduct. W is arbitrary and can force
every closed term to occur in reducts of every solution. Thus an
unconditional derivation from two different solutions fails. An
argument using hypothetical finiteness is still possible.

## Tests and notation

Use the last lift in the linked note, with only fixed prints.
H x = ⟨F(π₁ x), J x⟩, where ⟨x,y⟩ = λr.r x y and π₁ x = x K for
K = λu v.u. Take tagged b and different a fixed by H. Write A = π₁ a,
B = π₁ b. For a finite list D of distinct F-fixed classes containing A,B
use the columns p of that note. The tests are

    T(b,Ω) = Hᵉ Ω,    T(a,y) = a,                e ≥ 1,              (P)
    U(b) ∈ D ∖ {A},   V(a) = A,   U(p) = V(p) = π₁ y.                (C)

By the probe argument, (P) gives H y = y. By construction of the
columns, (C) excludes π₁ y ∈ D when (P) holds. Equality is pure β.

## A necessary change in the first projection

Project the two equations of (P). Join π₁(T(b,Ω)) to the literal
Fᵉ(Ω K), completing on that side as desired. Replay the b seed and Ω
marks on the first side as in [the probe proof](route-c-rooted.md#one-probe-at-a-time)
at X = a and Y = y. The changed endpoint equals A. A marked Ω is
replaced by y. Surviving literal Z marks change as in that proof.

Already for F = I the target reduces to Ω K. No Z fits. A is therefore
Ω K or y K. For A different from Ω K this forces π₁ y = A.

Now put Δ₃ = λx.x x x and use

    C = Δ₃ Δ₃,             F = Ω C Ω W.

Every reduct of Fᵉ(Ω K) is a nest of e applications with operators
Ω Cⱼ Ω Wⱼ, each Cⱼ a reduct of C, ending at Ω K. Each Cⱼ consists of
two or more copies of Δ₃ applied left to right. On replay each displayed
Ω may independently remain or become y. No Z can cover a spine position
since it reaches a binder. The Δ₃ spines contain neither mark. Changes
inside Wⱼ are unrestricted.

Every changed operator **still has no abstraction reduct**. Indeed if
the outer Ω changes to y, use the fixed pair spelling y = ⟨Y,J y⟩.
Then y Cⱼ = Cⱼ Y (J y), still divergent at every stack. This holds
regardless of the change at the other Ω. Compare the changed nest
with A = Fᵉ A. If M U = N V and neither M nor N can reach a binder,
then U = V. No step on either arm of a join can contract the root
application, so its right child is a join. In particular Ω U retains
its operand. After e cancellations

    A = Ω K    or    A = y K.

The first case is impossible. A = Ω C Ω W A has four operands on Ω
against one, and that head only repeats itself. Thus y K = A, excluding
(C) at every column. In fact y = a by injectivity of π₁ on fixed points.
This deals with every T, including ones that use the supplied pair at
the head and ones that contain unmarked copies of both controls.

## An operator for which every entry works

First a useful parameter. For any f let

    R_f = λr t.f (r r t),           G_f(t) = R_f R_f t.

Every value is f-fixed. If f has no abstraction reduct then G_f is
injective. Indeed take a smallest common reduct witnessing equality at
inequivalent arguments. Before consuming t a reduct still has the
reduced t as last argument and its operator can reach a binder.
After consumption it has a reduct of f applied to a reduct of G_f(t).
To see the split, reduce the two halves internally, then contract their
application. Under the pending binder the body is a reduct of
f (R_f R_f t) with t free. Even after further internal reduction and
substitution the outer f cannot consume the call. Thus the two kinds
cannot coincide. Two pending stops identify the arguments, and two
consumed stops give a smaller common reduct of the calls. In particular
both examples here have infinitely many fixed classes independently of
the probe.

Use any fixed point combinator Θ. With I the identity and N = λu v.I,
put

    Z_f(i) = Θ(λt.G_f(⟨i,t⟩)),
    C_f    = λu v s w t.Z_f(s N),
    F      = Θ(λf.Ω C_f Ω W),       C = C_F.

Thus F = Ω C Ω W. In particular F cannot reach a binder. The equation
is by unfolding Θ, never by contracting the loop to a function.
For i = I or Ω N set Aᵢ = Z_F(i). These two F-fixed classes are
different by G_F injectivity and the first projection of ⟨i,Aᵢ⟩.

Install H for this F and choose the tagged b. Choose i so A = Aᵢ ≠ B.
Use the following closed map on arbitrary t,

    lift(t) = ⟨t, Θ(λr.J ⟨t,r⟩)⟩.

For F-fixed t this gives the unique H-fixed point above t. Take
a = lift(A). Define

    U(x) = V(x) = G_F(⟨i,π₁ x⟩).

Thus V(a) = A and U(b) ≠ A by G_F injectivity. Use as D the distinct
classes in {A,B,U(b)}. The list is chosen before the histories. For
any p set y = lift(U(p)). This gives (C) and H y = y already.

**The changed head.** Write s(z) = z if i = I, and s(z) = Ω otherwise.
Put

    D_z = z C s(z) W,             E(z) = lift(G_{D_z}(⟨i,π₁ p⟩)).

At Ω we have D_Ω = F and E(Ω) = y. At y the first application consumes
the pair, leaving all remaining operands,

    y C s(y) W t = C (π₁ y) (J y) s(y) W t = Z_F(s(y) N) = A.

Indeed y N = I, so s(y) N = i in either case. This also works at free t.
Consequently G_{D_y} at every parameter equals A by a single unfolding,
and E(y) = a.

**The right field.** For this y there is a binary S with

    S(y,z) = J z,             S(x,y) = J x.

Use the index k printing y,y, available by the positive proof of H y = y.
Here is the construction in [normal generator notation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/finite-without-return.md#2-normal-generators),
writing Hⱼ for a list stage only within this paragraph. Under the
receiver binder put

    Lₖ(x,z) = Hₖ(x, Bₖ₊₁(z) Gₖ),
    Lⱼ(x,z) = Hⱼ(Pⱼ, Lⱼ₊₁(x,z) Gⱼ)       for j < k,

where Pⱼ is the first print at j. Abstract the receiver at L₀ to give
S. The front expansion of Bₖ(z) gives Lₖ(y,z), and the tail expansion
of Bₖ(x) gives Lₖ(x,y). The front expansions at the preceding levels
carry both equations back to level zero.

Finally take

    T(x,z) = ⟨D_z (π₁ z), S(E(z),z)⟩.

T ignores x. It gives H Ω at Ω and a at y, as required with e = 1.
The choice of S can depend on the entry. Its index can be found by
enumerating the finite proofs, without deciding membership in D.
There is no assertion of an open power law.

## Why the unused data matter

One may use the same W in both examples to make **every** spelling
of every solution contain any prescribed closed term in a reduct.
Take W to be a separate normal-generator list label with every closed
term printed infinitely often on the first side. Use a syntax interpreter
reducing to the literal term. For example encode variables, applications
and binders by three-way case abstractions. By recursion on syntax the
interpreter returns an environment entry, combines two interpreted
children by application, or abstracts a fresh variable and extends the
environment. Perform the recursive reductions inside the children,
leaving the assembled applications uncontracted. Guard the program
by the free numeral as in the generator construction. From any reduct
finish the forest, take fresh front expansions down the old child to
a later desired index, and evaluate that new print. None of this
depends on the list used for H.

Indeed join the solution X with Ω C Ω W X. All reducts on the latter
side retain W up to reduction as an operand. Thus even unlimited
closed data and identical bottom Böhm trees do not decide the tests.

[Checks](../experiments/route-c/probe_obstruction.py) use two reducers
on the selector, the rigid head, tagged unfoldings and the two list
moves. The first head detector missed a growing prefix in front of
pending operands. The test now checks its exact step separately.
The checks use sample data and schematic list levels. They do not
verify the unbounded proofs. The open question is whether hypothetical
finite exhaustion itself could force a change like the one above
without assuming a family of different solutions in advance.
