# Keeping the last arguments of a diverging computation

21 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7921374000) · [Controls](../experiments/route-c/prefixes.py) · [Problem](../research/problem.md)

The [example defeating all Ω depths](route-c-truncate.md#where-every-depth-fails)
passes a different sufficient test for an injection. The prefix we can
now ignore need not repeat, omit any term, be closed or have a finite
reduction graph. The last example defeats both tests. Informal proof,
with the full count still open.

## Test

Fix k ≥ 2. Call P short if **every pure β-reduct**, including P itself,
is an application headed by a lambda with fewer than k consecutive
initial binders. Thus neither a bare lambda nor a variable head qualifies.
Fix r ≥ 1 and use the following rule anywhere in addition to β, with
Ω = (λx.x x)(λx.x x).

    P A₁ … Aᵣ → Ω A₁ … Aᵣ        if P is short.                         (E)

Write ≃ for this conversion. W misses M if each reduct in this system
can continue to a term with no reduct of M as a subterm. Take closed W,M.

For every closed F and k there is a closed S, the same for every r,
with F(S t) =β S t. Unless S injects the closed β-classes, one p ≥ 1
works for every r, every X in Fᵖ(⋂ₙ im Fⁿ) and every closed H.

    H X ≃ W and W misses M   imply   H(Fⁿ z) ≃ W openly for all large n. (1)

All images and collisions use pure β. The range includes all periodic
points and points on complete backward histories. In particular a finite
fixed count forces (1) at all these points for **every** k,r. It suffices
to refute (1) once. A second fixed point distinguished by H modulo ≃
would do, by filling z with it.

## Three substitution facts

A short term stays short after appending arguments. Its operator can
never supply a binder. For any term T(x) the following hold.

1. If T(x) is short, T(a) is short for arbitrary a.
2. If T(a) is short but T(x) is not, T(x) β-reduces to an x head.
3. If T(N) is short and N starts with a head redex whose operator
   has at least k initial binders, T(x) is short.

For 2, specialize a violating reduct of T(x). A lambda result, a
different variable head or at least k initial binders on the operator
would still violate shortness. Only head x remains. This proves 3
too, since specializing that head to N gives a violation.

For 1, lift any finite reduction of T(a) through the substitution.
Keep each supplied part masked by x, skipping steps inside. If it
consumes an operand, keep that operand on the x spine and mask the
whole result. Exterior steps act on both terms and also substitute
into retained operands, with binders fresh. Thus the actual reduct
is the lifted reduct with some x spines replaced by arbitrary terms.
The lift has a lambda head of width j < k and at least j arguments,
since otherwise consuming them would expose a lambda. No mask can
cover the head or any prefix of this application. Nor can a mask
occur **immediately below** the j binders and increase the width.
Supplying those j arguments in the lift would expose x. This proves 1.
The argument works one name at a time and with other free names.

One further fact covers occurrences under binders. Replacing a short
subterm by another short term preserves shortness of the whole.
Track the two fillings as paired marks. Replay a reduction on the
changed side from the original, ignoring steps inside marks. Neither
filling can supply a lambda. At exterior contractions both substituted
fillings remain short by 1. If substitution nests marks, keep just the
outer pair. At the final head, a marked prefix is short on both sides
and stays so with its remaining stack. Otherwise the two heads have
the same initial binders since marks cannot be lambdas. Thus a violation
on the changed side would also occur on the original side.

## Confluence and two open axes

E preserves shortness in any enclosing short term by the replacement
fact. Two E steps commute up to at most one further step per side.
Inside a retained argument replay the step. Inside the discarded P,
the outer step still works. For a crossing prefix the shorter step
replaces a left part of P by Ω, leaving P short since it is then Ω
with some arguments. The longer step gives the same answer either way.

Against a β step inside P use closure under β. Inside an operand replay.
No β step can contract an application on the retained spine since P
never supplies a binder. An enclosing β step copies, erases or substitutes
into the E step, which remains valid by 1. Thus the β side takes zero
or more E steps and the E side at most one β step to meet. Iteration
commutes the two closures. By confluence of β and the E diamond, their
union is confluent (tile a peak by single-colour paths).

If T(a,y) ≃ W ≃ T(x,b) with a,b closed, then T(x,y) ≃ W openly.
Use the [two mask lifts](route-c-truncate.md#why-the-open-test-survives)
to closed answers. For E on the first path, if a mask covers a spine
prefix, the lift is already x-headed there. Otherwise consider P with
some parts masked by x spines. If this lift is short, replay E. If
not, a violating β-reduct must have head x. Indeed replay its exterior
steps with the actual fillings, ignoring steps inside masks. The free
x spines cannot contract at their heads. Any other violation would
persist, as in 2. Hence reduce to that head and mask the whole result.
At the lifted endpoint every y is under x. Both rules preserve this,
since E only discards a prefix and never supplies a binder. The other
axis interchanges x and y. A common reduct has neither name by taking
an outermost such head. Specialization gives the asserted equality.

## Reading the collision

Use the [finite cut and collision proof](route-c-truncate.md#cutting-and-transferring-a-collision)
with the following changes. In its V and P use d = max(5,k) dummy binders,
and in the bar use a followed by d−1 copies of I. The seed N has
d+2 binders on its operator. Use Church pairs ⟨x,y⟩ = λp.p x y
with fresh p, and the same enumerator E(n) and Scott indices as in
[the stream construction](route-c-truncate.md#a-tag-that-the-new-rule-cannot-shorten).

    G = λg n.⟨E(n),g g s(n)⟩       L = G G o       T(t) = ⟨L,t⟩
    L(b) ::= G G b | ⟨U,L(s(b))⟩ | (λn.⟨U,L(s(n))⟩) b.

Old entries U are arbitrary. No new rule can touch the skeleton.
G G reaches a binder and variable heads are never short. The only
places for an entire seed in a tag are still U and t. The tag retains
every secured print up to reduction, and pure β joins recover t.

Track whole seeds as before. Inside a half only tags can reduce. A
seed reaches a binder, so cannot straddle an E spine as a prefix.
If E discards a P containing marks, its reading is still short by 3
and 1, removing the disjoint marks one at a time. The marks have no
local free names, also when the reading uses an external parameter.
Thus reading generation j as the dummy abstraction around F^(m−j) z
respects E. The seed contraction itself uses pure β as before.

Consequently any successful test of equality to W cuts every indicated
seed after securing M, and a mixed seed tests like the seed for S I.
At a pure collision read outermost marks on the two paths with independent
names. The same tag edits and two open axes give (1). The collision
depth p is chosen before r. The exponent in (1) can depend on r.

## Gain and boundary

Suppose F z ≃ Ω z openly, for instance F z =β P(z) z with P(z)
short and r = 1. The Curry point (λv.F(v v))(λv.F(v v)) is then
equivalent to D D with D = λv.Ω(v v). Its reducts are Ωⁱ(D D)
using unary nesting. E adds only repetitions there. They omit the
normal λx y.x. Yet Fⁿ z ≃ Ωⁿ z cannot lose z. Thus (1) forces the
injection. In particular J = λx.x x x and R = J J give short R U
for **arbitrary** U, since R only grows copies of J. This covers
F z = R U z even with the universal stream of the earlier obstruction.

For a limit take F z = R z L with the Church stream above. At any
k,r, if H(F t) misses M, secure M in L first. Track a whole copy
U t′ L′ with U short, initially R. β cannot separate these operands.
An E step inside U or shortening just a prefix of U leaves a short
head. If the step discards U t′ or more, the indicated t′ disappears.
If it keeps both operands the head stays short by closure under
application. A step discarding a prefix strictly inside U also keeps
both operands. When discarding an enclosing short term containing whole copies, changing those copies
to U z L′ preserves shortness by the replacement fact. Thus replay
with z for t, ignoring internal steps of t. No differing copy survives
at a clean endpoint since its last field retains M. This gives
H(F z) ≃ H(F t) openly. The old Ω truncations give the same conclusion
since no growing R prefix matches Ω, and the stream skeleton survives.
So neither test detects a failure on the image. Yet A A t for
A = λv w.R (v v w) L gives an injection by the
[three head shapes](route-c-truncate.md#where-every-depth-fails),
descending to the penultimate operand in the R case.

## Checks and limits

[Two reducers](../experiments/route-c/prefixes.py) checked 5,133 stable
fillings, 849 high-redex cases, 2,664 exposed letters and 3,889 joining
peaks for retained lengths 1–3. The 264 over-budget fillings are unknown.
Checking only the deterministic head path misses width two inside
(λr.I (λs.Ω)) I I. Dropping every width restriction also breaks this
proof. For V = λv d f.f (v v I I), V V I I loops in four head steps,
but the identity reading (λd f.f z) I I yields z. Head factorization
excludes a lambda reduct for the loop. The loop can then be
discarded as a diverging prefix before the reading and cannot after it.
The remaining obstacle is to keep an interior argument while ignoring
unrestricted data on both sides.
