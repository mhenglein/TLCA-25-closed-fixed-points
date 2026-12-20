# Route C · Choosing a different test at every input · 20 December 2026

[Problem](../research/problem.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7884744044).
Ordinary arguments in λβ. Q001 remains open.

* On the [injective presentation](#the-two-open-equations-rule-out-both-hits)
  of any hypothetical finite example, **both** outputs in (65)
  miss even the periodic points for every permitted two-sided choice.
* For general unary programs the [finite choice result](route-c-inert.md#a-finite-choice-of-tests-reduces-to-one-universal-test)
  fails with countably many choices, even on an injective operator
  and even with actual exhaustion if a finite example exists.
  A single program can test an arbitrary finite set by entry into
  one fixed class. The menu need not have the special form (65).

## The two open equations rule out both hits

This part uses the ordinary [Cross readings §§1–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56a1d985df0756740835fca66ddaacda4a241881/notes/cross-readings.md#3-a-theorem-about-open-equations)
as a premise. Its lift H of any closed F is injective and has the same
periodic action up to bijection, including the full fixed count. Take
distinct H-fixed a,b. Allow any closed binary M and d ≥ 1 with

    M(x,b) = Hᵈ x = M(b,x)       in β with x free.

At a finite count such M exist at a collision centre b by the
[open collision argument](route-c.md#a-necessary-condition-for-any-finite-count).
Choose a different a. In §1 of that proof H x = ⟨F(π₁ x),J x⟩.
Start with the bare z and repeat U ↦ λp.p (F(π₁ U)) (J U) d times.
By induction this gives Hᵈ z up to open β and is the required chain
for each one-variable group in §3. Also M(b,b) = Hᵈ b = b.
Thus, for all closed u,v,

    M(u,v) in the image of Hᵈ   implies   u = b or v = b.             (1)

Indeed even the signed identity there suffices. On an image Hᵈ w the
d-fold reading gives [w] = [u] + [v] − [b] in the free abelian group
on closed β-classes. Compare the coefficient of [b].

Use the notation of [(65)–(66)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56a1d985df0756740835fca66ddaacda4a241881/notes/universal-dec20.md#191-just-two-equalities)
with Lₜ = M t, G = λx.Hᵈ x and any fixed point choice Θ.
A value outside the image of Hᵈ can never become periodic. Cancel any
steps to the cycle by injectivity, then go around it at least d steps.

* Lₚ a equals a at p = b. At **every other p** it misses this image by (1).
* For r = Θ Lₚ, r = M(p,r). If r = b, then b = Hᵈ p and p = b.
  Thus at every p ≠ b, Lₐ r also misses the image. In fact r itself
  misses it by (1).
* Lₐ(Θ G) equals a if Θ G = b and misses the image otherwise.

In particular the constant a history violates (62) for z ↦ M(z,a).
Every entry of a history with the two protected assignments differs
from b by the assignment to a. The exclusions hold even if d,M,Θ and
the entry are chosen after seeing the history. They use **both open
equations**. The single value Lₐ b = a in (66) is weaker.
Nothing transports a preferred operation or classifier back to F.

## A program identifying exactly two classes

Use [x;u] = λk.k x u with k fresh. All inputs are arbitrary closed
terms. Put

    R = λr u.r r [x;u]       A = R R
    S = λs.[y;s s]           B = S S
    D(z) = A [z;B].

Then D(z) = D(w) iff z = w or z,w both belong to {x,y} modulo β.
Indeed A B reduces to both D(x) and D(y), by expanding A or B.

For necessity each reduct has the form P ([x]ⁿ [z;B′]) where [x] means
prefixing one cell, B →* B′ and

    P ::= R′ R″  |  λu.P ([x]ᵐ u)       (m ≥ 1).

Every x and z may have reduced independently, including in the two
reducts R′,R″ of R. Induct on a step, taking u fresh at each layer.
R′ R″ opens a pending lambda adding one cell and reproducing R″ R″.
Applying a pending lambda concatenates its prefix with the supplied
tail, also under further pending binders. The receiver of each cell
is a bound variable. All other steps stay in the displayed arguments.

At a common reduct finish just the pending applications until the
function child is an application. This is deterministic and finite
since each such step removes one pending lambda. Compare the two
arguments. With equal prefix lengths the next cells give z = w.
If the left prefix is shorter, its z cell faces x. At the right w
cell the left now has a reduct of B after one or more tail readings.
Every finite prefix of B is y cells up to β by unfolding S S.
Applying the two pair projections therefore gives z = x and w = y.
The reverse order gives the reversed conclusion.

Hence for any finite nonempty list S of closed terms construct a closed
program D and closed d with

    D z = d    iff    z belongs to S modulo β.                       (2)

Keep D injective outside that fibre. Start with identity for the first
member. For a new member t postcompose D by the preceding construction
at x = d, y = D t. Take A B as the new d. The exact equivalence above
proves the induction even for repetitions. No equality decisions enter
the construction.

## One common target

Use the [SK stack tree U](route-c.md#stress-test-for-the-restriction).
For each d we can compute a context J such that J(v) = U iff v = d.
Indeed compile d by bracket abstraction to SK. Unfold the tree along
that postfix word. At the selected node replace the top field by v.
The old top equals d by the stack equations, even when divergent.
Each ancestor and the selected node has form λk.k t₀ t₁ t₂ t₃ with
closed fields. Successive applications to the corresponding four-way
selectors return the specified field, so equality to U implies v = d.
This uses actual projections, not just the presence of a subterm.

Take Ω = (λu.u u)(λu.u u), F x = Ω x U. The only step of Ω repeats it,
so both arguments cancel by confluence. Thus F is injective. It fixes

    Xₙ = R R Nₙ,   R = λr t.Ω (r r t) U,   Nₙ = λz₁…zₙ v.v.

These are different. Every reduct consists of zero or more Ω layers
with independently reduced U fields, ending in R′ R″ Nₙ or the pending
(λt.Ω (R″ R″ t) U′) Nₙ. The two steps of an unfolding and internal
U steps preserve this description. Neither terminal has head Ω with
two arguments. Stripping the layers at a common endpoint gives the same
last normal tag. All solutions lack a lambda reduct by confluence.

Fix different answers a,b from this family. For any S with b on its
list, take (2) and the corresponding J. Then

    C_S(z) = Ω a (J(D z))
    C_S(z) eventually reaches a fixed class  iff  C_S(z) = a  iff  z ∈ S.

Indeed cancel the initial steps to fixedness, then compare C_S(z) with
Ω (C_S(z)) U to obtain both equalities. The converse follows from
F a = a. Enumerating S = {b,t} over all closed texts t covers every
input. No finite selection covers every constant history. Even for
protected histories use [(1) of the history test](route-c-inert.md#a-finite-choice-of-tests-reduces-to-one-universal-test)
on a finite selection, since each test fails on some constant history.

## Transporting the test to an arbitrary fixed count

For any F write P x = [x;U] and Q for first projection. The fixed
classes of W = λz.P(F(Q z)) are exactly P applied to
the F-fixed classes, by Q(P x) = x and the fixed equation. The second
field can test S by using [a;J(D z)]. But this maps to P a in one
step for **every** z when F a = a. So that version fails the test
for eventual entry.

Instead apply the same Cross readings lift to W and call the result
H. For any d ≥ 1 the outer step of Hᵈ z is
[[F(Q(π₁(Hᵈ⁻¹ z)));U]; J₀(Hᵈ⁻¹ z)] with J₀ the lift's list.
Thus every H-fixed class has form [[a;U];w] with F a = a.
Each such a has exactly one lift a′ by Cross readings §1. It lifts
each periodic point of W and identifies any two periodic points of H
with equal first projections. Use

    C_S(z) = [[a;J(D z)];w].

This equals a′ on S. Off S the second field of the first pair differs
from U, so the result is outside even the image of H. Injectivity again
rules out eventual entry. With b′ a distinct lifted answer, take the
menu {b′,t}. If F has finite count the list of H-fixed classes itself
is one possible S. It then accepts every fixed argument, while missing
every entry of a protected history. Indeed either assignment would
identify any such fixed entry with its assigned class, so protect all
pairwise inequalities of the list. To defeat any finite selection of
sets from the menu use the [nonperiodic history](route-c-inert.md#choosing-the-history-without-assuming-a-finite-count)
and pass to a tail beyond the last visit to their finite union.
Indeed a repetition would make one entry periodic. The identity is
outside the image of H by its pair shape, hence has a nonrepeating orbit.

For a one-sided example in (66) take any L with L_b′ = λz.Hᵈ z and
L_a′ b′ = a′. Replace L_t z by

    [[π₁(π₁(L_t z)); J(D t)]; π₂(L_t z)]

using the full fixed list for S. At t = b′ this is the same operator
after abstraction over z, since Hᵈ z has the displayed two pairs and
the U field even with z free. At t = a′ the prescribed return at b′
is unchanged. In fact every original fixed answer at a fixed t is
preserved. But at every protected p the first test in (65) now misses
the image of H. This construction spoils a proposed test while keeping
(66). It does not rule out a different one-sided L that succeeds.

**Checks.** Run `python3.12 -B experiments/route-c/menu.py`. The two
reducers check the two expansions, pending shapes, tag unfoldings and
tree projections with divergent terms. A first prototype missed the
index shift under the cell binder. The capture control tests the repair.
These checks do not prove the universal arguments or certify the lift.
