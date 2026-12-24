# One common tagged value and separate targets of different arities

**Correction.** [The original rotating targets fail](route-c-unanchored.md).
A139 rules out finite count under separation. A single closed
injection defeats the admission test in every effective proof order.

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7926073504) · [Problem](../research/problem.md) · [Checks](../experiments/route-c/wheels.py)

Ordinary argument in λβ. The [tagged promise](route-c-priority.md)
failed because the designated answers were already connected by
one program of fixed points. Here **all** its closed outputs equal S
before the first optional decision. We can still separate arbitrarily
many other targets with no optional grants. With finitely many optional
grants there is a closed injection of all closed classes into fixed
classes outside S. The proposed recognizer below is impossible.

## Install the mandatory links

Use the literal [C021](../research/claims/C021.md) classifier F = λx.H(x)
with Scott zero t₀, successor s, tᵢ₊₁ = s tᵢ and d = λu.t₀. Write

    V = λr t.H(r r t),            W(t) = V V t,       S = W(I).

The raw ends are E tᵢ and E (d tᵢ). At zero give S. At odd indices
give W(t) for an enumeration of all closed terms t up to β. At even
positive indices give S except for optional grants x accompanied
by a finite proof F x = x. Each address decision is total.

Here is the required head behavior. With e in place of E in the
literal template write Wₑ. Take Θ = D D with
D = λr f.f(r r f), restoring the recursive call literally. Put

    E = Θ (λe t.select(t) (λu.Wₑ(tag(t))) (λu.read(t)) I).

The variable u is unused. On every supplied index select(t) with
two fresh arguments returns the first for a mandatory entry
(including defaults), the second for a grant. Its head path reaches
the chosen variable with no operands. Use ordinary numeral computation
and a forward interpreter for read and tag. On the index for zero
and defaults, tag gives I. On a grant, read gives the literal submitted
text by reduction. Use program recursion on the numerical controller
as in the [old construction](route-c-promise.md#the-family), separate
from Θ. The syntax of F is available without running the controller.

Before the first binder of any mandatory raw end, the pending final
operand is the supplied index, then I, then the actual argument of
W. Indeed substitution for the two branch variables preserves the
head path up to selection. The first binder is exactly H(W(z)) for
that argument z, with E restored literally. All W(z) are fixed.
Every pair has equal images under F by realization. Thus all raw
ends are equal to S by fixedness. The kernel now gives injectivity
of F on closed β-classes, including when there are infinitely many
grants.

## Separation before any grant

Use the [rotating seeds](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5b75f38c06c412d4b309ae774c83dd7d3e7057dc/notes/rotating-seeds.md#1-precise-statement)
directly on the literal H. For n ≥ 1 write R⁽ʲ⁾ for j copies of R
in left-associated application and set

    Rₙ = λx₁ … xₙ.H(x₁ … xₙ x₁),             Bₙ = Rₙ⁽ⁿ⁺¹⁾.

Then Bₙ opens in n steps to H(Bₙ). Rₙ has exactly n+1 leading
binders in every reduct. After those binders the C021 stage has
an infinite head path, independently of its payload. Thus Rₙ
cannot meet Rₘ for m ≠ n, I or a supplied index (the last two
have head normal forms).

An application reduct of Bₙ has last argument a reduct of Rₙ.
This follows by [exact head factorization](../research/claims/C019.md),
since consuming the last operand gives the field binder immediately.
It cannot meet another Bₘ or a mandatory raw end before entering W.
Nor can it meet W(z) at an application, **even with arbitrary z**.
Splitting off the last operand would give

    Rₙ⁽ⁿ⁾ = V V.

Apply both sides to Ω. The right gives W(Ω), fixed. The left gives
the following term with n−1 copies of Rₙ inside the parentheses.

    Hⁿ(Ω Rₙ … Rₙ Ω).

Each group of n head contractions replaces the leading Rₙ and its
n arguments by H on the rotated string, duplicating the first
argument at the end. Continue inside the old payload. Cancel n
applications of F by injectivity. This would give W(Ω) equal to
an application with no binder reduct.

With no optional grants, minimize common endpoint size for Bₙ
against any other Bₘ, any W(z) or any literal list end. Only a
binder is possible. Its two paths therefore come from H(Bₙ)
and H(Y), with Y the corresponding Bₘ or W(z). The
[C021 chain](../formal/FrontierResearch/Links.lean#L188) gives a
smaller join of Bₙ with Y or a literal end. Indeed follow the first
edge leaving the literal Bₙ. It cannot itself be a link, since Bₙ
is not syntactically a raw end. The smaller join contradicts minimality.

Even with grants a collision between Bₙ and Bₘ, n ≠ m, requires
their class to be S. Otherwise Bₙ is unlisted, so
[C020](../research/claims/C020.md) shortens a smallest join directly.

## Why finitely many grants still leave an injection

Adapt [the serial delay](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5b75f38c06c412d4b309ae774c83dd7d3e7057dc/notes/stopping-printers.md#1-delaying-a-tagged-solution).
Guard every application M N in F recursively as i M′ N′ to obtain
the normal code F′. Let K be first projection. For closed q put

    p(q) = λi j k.j F′ q
    U = λr p a.p I K I (r I…I r p) a
    N = λu₁ … u_g.U                  (g unused binders)
    X(q) = N I…I N p(q).

Both strings have g separate arguments I. Write A(q) for the first
binder λa.p(q) I K I X(q) a. It reduces to H(X(q)) in c parallel
rounds independent of g and q, by selecting and decoding F′ before
supplying the two arguments. This gives fixedness without η.

Use the directed budget d(X,Y) counting parallel rounds on the X
side of a join. Take b bounding d(y,H(y)) for the finitely many
literal optional ends y, or zero if none. Choose g > max(b,c).
Minimize cost over hits of X(q) with any literal end or W(z),
varying both tags. An application join with a mandatory end or W(z)
is impossible. Its last operand p(q) retains at least three binders,
excluding an index or I. At W the operator equality would give
N I…I N = V V. Applied to λi j k x a.a the former returns I, the
latter an output distinct from I by [C020](../formal/FrontierResearch/Payload.lean#L181).

For a mandatory hit at a binder, exact factorization on the right
gives a comparison to H(W(z)) at the same cost. For an optional hit
at **any** endpoint, append the comparison to H(y), paying at most b
by the directed triangle. In either case the comparison now ends at
a binder. At least g rounds are needed to remove the guards. Until
they finish the only redex outside q is the next spine step. After
the g-th guard advance the left to H(X(q′)) for free,
where q′ is a reduct of q. By
[directed projection](../formal/FrontierResearch/Directed/Project.lean#L145)
there is another hit at cost at most the old minimum plus b−g.
This is impossible.

Finally minimize cost between X(q), X(r) for q ≠ r modulo β.
An application join implies q = r by comparing the untouched
outer code constructors. At a binder use A(r) on the right and
pay at most c to reach H(X(r)). The same descent now decreases
cost by at least g−c, since list hits are excluded. This proves
injectivity. In particular S is missed.

**A computable bound on the disputed proof index.** At the start of
a query compute b using only earlier optional ends. Proof search
terminates since all their grants occurred. Take g = 1+max(b,c).
In case A there is no later grant, so this is already a valid g.
The whole injection misses the targets, as the same cost proof shows.

Fix n and minimize d(X(q),Bₙ) over hits. An application join is
impossible since p(q) has a head normal form and Rₙ does not. A
binder join on the right comes from H(Bₙ) literally. Debit g and
project as above. A list hit was excluded, so cost strictly drops.
Thus i in A is at most the code of any fixedness proof for X(I),
computable from the past. This bound can be used to ignore later
queries. It does not bound the time of a possible final grant in B.
The argument actually only needs the earlier comparisons on
branches where the query starts, even if other histories diverge.

## Original test (now refuted)

Use S,B₁,…,Bₖ₋₁ for [the one-disputed-grant test](route-c-promise.md#information-given-to-the-recognizer).
Count only optional grants in its log. In B require a Bₙ = S among
the targets, which follows from any collision above. The same
bounded simulation works. At the last optional grant a collision
would force erroneous acceptance. With separation, a permanent
wait would force erroneous silence. Otherwise all closed proofs are
classified and the count is k. This is only a sufficient condition.

The [script](../experiments/route-c/wheels.py) checks rotations
and delayed openings on a finite field fixture. The first test used
too few inner contractions. Each rotation takes n, even under an
earlier field. The [new argument](route-c-unanchored.md) supplies a different
fixed family and rules out the recognizer.
