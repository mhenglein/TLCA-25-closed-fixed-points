# Signed separation with every finite menu present

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7893201616) · [Problem](../research/problem.md) · 20 December 2026

**The [finite observation condition](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7893154029)
and [signed isolation](route-c-orbits.md#all-fixed-classes-as-sources)
can hold together in pure β.** One closed injective F works even
with its whole image in the observation condition and its whole
fixed set supplying the steps. Every normal-tag seed below stays
isolated from every other fixed answer. The common upper bounds of
all answers miss even eventual periodicity.

This ordinary counterexample to a proposed inference has **infinitely
many fixed classes**. In particular it lacks the collapse of tags
required at finite count. It does not decide TLCA 25.

## An operator with no missing observations

Use I = λx.x, δ = λd.d d, Ω = δ δ. Set

    U = L M,      Q = λj.j L M,      F = λx.Ω U x.

Here L,M are the closed normal halves of the [stack tree](../experiments/route-c/patterns.py)
in the [earlier stress test](route-c.md#stress-test-for-the-restriction).
For clarity, L = λg.g g I. In M = λg s k.k (top s) (g g s₁)
(g g s₂) (g g s₃), use the expanded stack operations. For
K = λx y.x, S = λx y z.x z (y z), J = λx y.y, write
[t;r] = λc.c t r. Then top s means s K and the three arguments are

    s₁ = [S;s],    s₂ = [K;s],    s₃ = [(s J K)(s K); s J J].

These are expressions in the variable s. No application of a
defined stack operation remains. Thus M is normal and Q I →* U.

Each postfix SK program has an address in U. Its top field reduces
to a representative of the value by the stack projections. By
bracket abstraction this works for every closed term, including
divergent terms. Given any finite menu, push its programs successively,
each time leaving the previous result below the new program. Use the
top field at each program boundary. These positions are disjoint
under permanent bound variable heads. Join each value to the requested
term by confluence. Every further reduct still contains a reduct
of each term. Separate occurrences can be requested with repetitions.

Ω only stutters. Both operands in Ω u v cancel by confluence, so F
is injective. Call a term rich if it has the preceding permanent
menu property for every finite menu. This is invariant under β by
confluence. Every member of im F is rich and a zero (has no abstraction
reduct). If H(F x) is not rich, expose the missing menu inside U
before reducing the application of H. Since this display cannot be
permanent there is a reduction losing all copies of the supplied
zero. Indeed each surviving copy still contains the whole menu.
Replay the exterior steps with a fresh variable replacing the entire
zero. No crossing redex could use it as a binder. Hence H(z) is
openly constant, even before precomposition by F.

Let Θ identify the whole image of F and be the least such equivalence
compatible with application. If x Θ y and x ≠ y, then x is rich.
Otherwise in a finite contextual proof each step starting in the
class of x has a constant context by the last paragraph, so none
can leave that class. In particular if H distinguishes two fixed
points then H(w) is rich for **every** w in the Θ-class of the image.
This covers both signs, arbitrary intermediate terms and column reuse.
It holds here without using any seed collision.

## Two kinds of terminals

Write Z[w] X = Ω w X. Its field w may change independently of X.
For any closed normal t take

    A(s) = λy v.y y (v I) s,       R = λs q.q A(s),      P = λk.k δ Q,
    Vₜ = λv p f.f (v v t R P),      Bₜ = Vₜ Vₜ t R P.

All displayed halves and codes are normal. R x P and F x both reduce
to Ω U x at free x. Thus these are the [tagged fixed points](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/21a3509302577dc1b384559b953d516376cfcd5f/notes/joint-seeds.md#1-two-kinds-of-marked-terms).
For histories take Nᵢ = λx₁…xᵢ u.u, G(z) = λp.p z with fresh p and

    D = λd y v z.y y (v I) (d d y v (λp.p z)),
    Hᵢ(n) = D D δ Q (Gⁿ(Nᵢ)).

G is syntax for a wrapper. All labels are normal, and stripping the
application-headed wrappers from the outside recovers n then i.
Each terminal has one redex before opening. The following openings
extend complete development.

    Bₜ →* Z[U] Bₜ,                   Hᵢ(n) →* Z[U] Hᵢ(n+1).

Thus the Hᵢ are computable complete F-histories. After any finite
prefix of Z fields, cofinal displays have such a prefix followed
by the literal terminal, at the advanced index for a history.
Fully develop all old fields and do one opening each round.
These rounds extend full development, so the parallel diamond
makes them cofinal as in the [waiting proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/21a3509302577dc1b384559b953d516376cfcd5f/notes/binder-return.md#a-waiting-program-with-a-specified-failure-path).

Here is the comparison with arbitrary reductions. In the head
computation to the first Z layer, count operands of the head binder.

    Bₜ      4, 3, 2, 2, 1, 1, 2, 1       then 3 at δ
    Hᵢ(n)   4, 3, 2, 1                   then 3 at δ

For the seed the stops after the first one are
(λp f.f Bₜ) t R P, (λf.f Bₜ) R P, R Bₜ P,
(λq.q A(Bₜ)) P, P A(Bₜ), A(Bₜ) δ Q and
(λv.Ω (v I) Bₜ) Q. The history consumes d,y,v,z in order.
At any stop allow arbitrary internal reductions of the binder and
operands. This covers all reducts up to the first layer because
internal steps before consuming a binder replay after substitution,
including reductions of copied or unused arguments. More explicitly,
an internal step stays at that stop, and a root spine contraction
takes its reducts to internal reducts of the next stop. In both
lists the successive head lambdas are already present in the body
or supplied by a normal argument. Once exposed, Z keeps both operands.

At the three-operand stop before Z, the head retains at least two
binders and cannot meet δ. The four-operand stop retains the exact
normal data. In particular Vₜ has three initial binders and D has
four. To compare two terminals extend a join to a cofinal
display of the first. The second reduces to that very display.
At positive depth its first stop there has head δ with three
operands. Only the exposed Z case fits. Its right operand is a
reduct of the next terminal, whatever happened in the field.
Induct on the remaining depth. At depth zero the literal four
operands force the initial stop with all data intact.
This recovers type and tag, or
type and both indices, since the two indices advanced equally many
times. In particular every Hᵢ(n) is aperiodic. Equality to a positive
F iterate would equate Hᵢ(n) and Hᵢ(n+k) by unfolding and cancellation.

## What an arbitrary path can change

Take disjoint sets of columns I₊, I₋. A forward step uses any closed
program on a finite tuple of arbitrary fixed classes and changes
them all to one entry of I₊. A backward step reverses that rule at
one entry of I₋. Let ≤ denote finite reachability. It is compatible
with application by postcomposition and concatenation. Every such
step lies in Θ.

**Exact description.** From Bₜ the reachable terms are precisely

    Z[w₁] … Z[wₘ] X,       U ≤ wⱼ for each j,

where the layers nest on the right, m ≥ 0, and X is Bₜ or Hᵢ(n)
with i in I₊. The field condition uses the same ambient preorder.
For sufficiency open the seed m times. Change the terminal if
requested by a projection, then change each field in its own context.

For necessity first observe that a suffix equal to a fixed point
must have all its displayed fields equal to U, and its terminal
equal to that same fixed point. Cancel one layer at a time against
the fixed equation. Similarly, equality to Hⱼ(k) requires its terminal
to be Hⱼ(k+l) after cancelling l layers. Both statements use the
terminal comparison above.

Here is the replay used for arbitrary programs. Write the starting
side of a step as P A₁ … Aᵣ and the other as P B₁ … Bᵣ. The A's
are closed zeros. Along any reduction of the first side maintain a
template T with fresh holes xᵢ, initially P x₁ … xᵣ. Each occurrence
of xᵢ is filled independently by a reduct of Aᵢ. Also P B₁ … Bᵣ
reduces to T[B/x]. For a step inside a filling update only that
filling. Otherwise the redex is in T, since no filling can supply
its head lambda. Contract it there and on the B side. Substitution
copies or drops holes just as it does the closed fillings, also
under binders. This proves both invariants by induction. The holes
are disjoint leaves, regardless of the number of copies.

Join the starting side to the displayed value and extend the join
to a cofinal display **chosen from the displayed value**. Its first
m fields reduce independently. Each further layer comes from one
terminal opening there, hence contributes a reduct of U. This is a
statement about that chosen endpoint, before replay. The program
path to it need not create any of those fields in the same way.
Positions are determined by following right children through the
chosen layers. A print inside a left child's field is never on
that right branch, even if it is identical to the terminal.
Apply replay along the whole program path. For each
field not covered by a larger hole, let Tⱼ be its subtemplate.
The field is closed, so λx₁ … xᵣ.Tⱼ is a closed program. Its A
value equals the old field and its B value gives the new one.
Thus old ≤ new with exactly the original sign and column, including
for reverse steps. Transitivity gives U ≤ new. This allows arbitrary
changes inside fields. Even a printed terminal there can occupy a
hole, but its position stays inside that field. An unmarked copy
of the same syntax does not change.

Outside the fields a site must be an entire suffix, possibly the
terminal. Indeed Ω and Ω w have too few operands to equal a member
of im F. Proper application prefixes of the literal terminals reach
binders and their internal codes are normal. A surviving reverse
input is therefore impossible outside the fields since its column
is in I₋. A surviving forward input there must equal Bₜ and replaces
one suffix by an entry of I₊. All suffixes lie on the same right
branch, so disjoint holes can cover at most one of them.
This proves closure under the step, including changes of fields
above the replaced suffix. It proves the description by induction.

Consequently the only fixed answer reachable from Bₜ is Bₜ. For a
periodic value the terminal must be periodic by cancellation of the
displayed layers against a multiple of the period longer than m.
It must therefore be Bₜ, and the same cancellation gives the
original value as a power of F on Bₜ, hence Bₜ itself.
Reversing paths swaps I₊ and I₋. With just forward steps the common
upper bounds of all fixed answers are exactly the displayed values
ending at a history. Each is accessible from every fixed input by
the same opening and change. A value ending at Bₜ cannot also be
reached from a second seed, by cancelling common layers and using
the terminal comparison. These upper bounds never become periodic,
by injectivity. The same conclusions hold with only two different
seeds as allowed inputs and the corresponding field preorder.

**No swap of two seeds.** If E b = a for distinct seeds a,b,
replay at a cofinal display of a with input b. No suffix there
equals b. Only field holes remain. For any closed c, E c therefore
has a display ending at a with possibly arbitrary fields. If E c
is fixed, cancellation gives E c = a. Taking c = a excludes a
swap. This proves no assertion about general finite fixed sets.

[Finite checks](../experiments/route-c/payloads.py) replay the exact
openings with two reducers and test copying, erasing and storing
terms inside two fields. They do not verify the unbounded proof.
The next issue is what a **collision** of the normal tags would force
beyond richness. The example has none.
