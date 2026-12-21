# Why the local-name condition in (698) matters

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7924682880) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/local_name.py)

The **unrestricted** version of [(698) at 5b75f38](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5b75f38c06c412d4b309ae774c83dd7d3e7057dc/notes/universal-dec20.md#2491-two-independent-specializations)
is false for both tests of §248. This leaves (698) as stated for
zeros untouched. Use exactly the guarded generators (695)–(696),
including the requirement that raw children use no local names.
Write L₀(M) for the initial stage with the initial base tail
as in (686), with the outer letter a free and h filled by H.

Take A = λr.Ω, x,y fresh. Put

    P(x,y) = λa.L₀(c(x (y a))),        c(u) = λb.b u.

Thus a is deliberately bound inside the datum. P(x,A) reduces to
the list form with datum x Ω. P(A,y) reduces to the one with datum Ω.
But P(x,y) fails the list test.

Indeed every reduct retains the literal subterm x (y a) with a
bound by the outermost binder. The subterm is neutral and normal.
With that binder opened, replace the occurrence by a fresh z.
Every step replays on the changed term, since no copy can supply a
binder, no step is internal and the only local name in the occurrence
is the never-substituted a. Loss of all copies would give a reduct
independent of z. Reclose a. The changed term is β-equal to J c(z)
by (696), so filling by two different closed normal forms contradicts
the injection of §247.2.

If P passed, [§248.1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5b75f38c06c412d4b309ae774c83dd7d3e7057dc/notes/universal-dec20.md#2481-reaching-the-forms-after-arbitrary-reductions)
would give a literal form by **forward** reduction. In that form
each free x is in some raw u of c(u). The application with operator
x also lies inside u, since u has an argument position at its
boundary. Thus u contains the outer letter a, forbidden. For the
driver test take Ω P(x,y). The two specializations still pass.
Every reduct is Ω P′ with P →* P′. In (682) such a root must be
an atom, since Ω is neither a binder nor an application ending in I.
Its child would be a list form, already excluded.

The same example works at **every solvable closed A**. Given a head
normal form λv₁…vₙ.vᵢ T₁ … Tₖ for A, let U be a constant returning I
after k+1 arguments. Use D(x,r) = x U … U r with n copies of U.
Then D(A,r) = I even at free r. Use D(x,D(y,a)) as the raw datum.
It is still neutral and normal, and the same
replay applies. Its whole spine stays inside the raw field because
each step from x towards that root is through an operator position.

This explains why the [screen proof](route-c-screens.md) allows
local names. It cannot deliver (698) with arbitrary inputs and the
original raw-field restriction. The two displayed outputs on the
axes do not imply any finite fixed count. The script simplifies
future prints and checks the axes and finite replays only.
