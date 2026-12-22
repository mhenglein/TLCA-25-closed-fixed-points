# Can an advancing proof supply the test of a changing index?

22 December 2026, #150. Base d558744. Use [the moving argument](whole-input.md)
and its notation. The obstacle there is a fixed comparison that can supply
unboundedly many advances on repetition. Test a new outer program that
inspects its current index before each advance. First require a
deterministic chain of head states and one payload. Ask whether the
earlier counterexample extends, including by abstraction over the index.
For an unrestricted upper bound we would need to control all finite
comparisons with copying, losses, and work under binders. Even a bound
per comparison would still need a separate argument about moving between
comparisons. Stop the new clock route after five to eight failures without
a reduction of this gap.

## One redex outside the moving argument

Use the Scott zero 0 = λb c.b, the same s(t) = λb c.c t as before,
n̄ = s^n(0), and N(w) = λa.w(s a). Inline templates. Take

    S = λt p.p p t              B = λl n w d.d d (s n) N(w) d
    L = λr t.t B S r            D = λd n.n B S L n
    M(n,w) = D D n̄ w D          C(t,m,w) = t B S L m w D.

All four programs are beta normal. Reserve the second-last position
for w and put a *second supply of the program* in the very last
position. The latter is important for preventing work underneath
the last binder. For any term w there is this weak head calculation.

    M(n,w) →² C(n̄,n̄,w)
    C(s t,m,w) →² S t L m w D →² L L t m w D →² C(t,m,w)
    C(0,m,w) →² B L m w D →³ (λd.d d (s m) N(w) d) D
                           → D D (s m) N(w) D

Here t and m are normal Scott numerals. In the penultimate state,
called a pulse, the head redex has no further arguments. At every
other state there is at least one further argument. On the first
block the gap through the pulse is 8 head steps, then 14, then 20,
and so on. In general the gap starting with M(n,w) is 8+6n.

The individual stops matter. At an incomplete supply to S or L
the body still has a bound head. At an incomplete supply to D the
same is true. At an incomplete supply to a numeral the body is
either B or has a bound head. At an incomplete supply to B the head
is bound and the arguments are normal except for the N(w) now being
formed. Thus at *all* stops the unique redex outside the payload
is the indicated head redex. Before the pulse the payload, with all
its own work allowed, is the penultimate argument. At the pulse it is
the whole N(w) under the binder, possibly already reduced. No occurrence
of d is in this subterm. Substitution for d just removes weakening
there. The zero case uses the same descriptions without any S or L
supply. The unneeded formal d of D is intentional.

Consequently any reduct follows the same schedule with arbitrary
interleaved internal reductions. A parallel round moves at most one
position on that schedule and does at most one parallel round inside
the current payload. A round entering a pulse does its internal
work on w, then wraps it in N. A round leaving a pulse does it on
the new operand under weakening. These statements follow also by
directly inspecting the root and application rules of parallel beta.
Two reducts from M(0,u), M(0,v) which are literally the same must
have made **the same number of head steps**. From the endpoint take
head steps to the next pulse (zero steps if already there). This
distance and the distance from that pulse to its successor determine
the block and the position uniquely. Head steps are deterministic.

**Lean test.** On d558744 in formal/, Lean 4.33.1 with the imported
finite terms and Head, run lake env lean --stdin with external
Pulses.lean SHA-256
41c5f38466899e8c21e1505864e57417f6f48c018b6f40f8302dcb1b9b2c0719.
Pulses.pulse checks all the head transitions to the pulse in 7+6n
steps with extra argument, then one root step to the next block.
Pulses.phase checks that any two runs from a common term up to a
pulse determine the same distance and index even for arbitrary
payloads. Both report propext and Quot.sound. The inspection of
internal reductions and the following kernel calculation are ordinary
proofs.

## One-comparison price and a failed simplification

Put K'(X) = M(0,λa.X a), with no redundant pair. For r ≥ 0 let

    h(r) = max {j ≥ 0 : 3j²+5j ≤ r+1}.

This counts new operands installed on reaching pulses, even before
their last supply. If d(K'(X),K'(Y)) ≤ r then for j = h(r)

    d(X(s^j z), Y(s^j z)) ≤ r+j,   z fresh.

Indeed the cumulative length to the beginning of block j is
3j²+5j, with the preceding pulse one step earlier for j positive.
At a common reduct the stage calculation extracts a common payload
at some i ≤ j. It reduces from N^i(λa.X a) in at most r parallel
rounds, because the wrapping of earlier steps by N preserves them.
It also reduces from N^i(λa.Y a). Use congruence with N another
j−i times, then advance both starts to λa.X(s^j a), λa.Y(s^j a).
The parallel rectangle keeps the bound when advancing the left.
On the right use j parallel steps for the j administrative supplies.
Project them over the right arm, paying at most j more on the left,
and strip the persistent binder. Hence the kernel is still exactly
open agreement at some shifted input. Sufficiency uses i blocks and
ordinary congruence, just as in the paired version.

The stronger bound r fails for this unpaired program. Let Y be Ω,
I identity and X the term

    (λx₁ … x₈ a.Y a) I I I I I I I I.

Use r=8, so j=1. In eight rounds reach the beginning of block one
on each side and simultaneously discharge X's eight binders on the
left. During the eighth round only, also contract the application
installed in the payload on the left by the preceding pulse.
This gives λa.(λu.Y u)(s a), exactly the unreduced payload on the
right. Yet X(s z) needs nine rounds to reach Y(s z), whose only
reduct is itself. Before the last supply there is only one possible
nontrivial contraction at a time. This test invalidates dropping the
administrative charge solely by appealing to the arity record.

Using B_0(X) = λa.⟨a,X a⟩ in place of λa.X a recovers the bound r
by the forced pair and binder argument of whole-input.md, with
exactly the same smaller j. For any one of these clocks an individual
comparison of the encoded terms has an effectively bounded reading.
## What this excludes about the advancing datum

For the specific moving datum of whole-input.md, taking
c_i = λu.M(i,N^i(u)) enables advances under u. But
λu.c_i(N(u)) cannot *reduce* to c_(i+1) keeping this advance unpaid.
After the outside supply it has the clock of block i, not i+1.
Any advance out of i has to pay for the very same pulse in that
copy. Before supplying N(u), work in the body of c_i already uses
the same steps. More explicitly the one marked occurrence of the
clock persists through that application, so the count of steps in
its trace up to the endpoint is exactly 8+6i. The fact that the
program has the same beta class at every stage would not answer
this residual question.

The obvious repair uses an extra changing argument p, advancing
under λp and incrementing it when passing the datum back. Without
inspection, use D₀ = λd n w.d d (s n) N(w) and

    c_i = λp u.D₀ D₀ (s^i p) (N^i u)
    h(c) = λp u.c (s p) (N u).

Then h(c_i) reduces to c_(i+1) without using a single step on the
displayed D₀ D₀. The old counterexample applies, supplying the
Scott zero on the exterior copy. Mere retention of a changing
normal index does not prevent unbounded progress.

For D, the parametric inspection gets stuck. In fact there is no
root-active open carrier body T(p) whose zero and one instances
*reduce* to the two consecutive M states by supplies **disjoint
from the head trace in the carrier**. Precisely, suppose those
two paths may do arbitrary work below the head positions, but no
change to the successive weak head arities of the two instances.
An open infinite head reduction stays infinite under substitution
with identical arities, by the head rules. This contradicts the pulse
gaps at the two literal endpoints. In the proposed repair
D D (s^i p) w D itself takes 2+6i steps to p B S L (s^i p) w D
and has no further head step. Even if one replaces p by some E(p)
with E(0) =β 0 and E(s 0) =β s 0, the zero inspection cannot run
past an unknown head in E(p). If E(p) has a head normal form with
a bound head, the zero instance and normality of 0 force that form
to be exactly 0, by persistence of its binder and argument counts.
The one instance rules that out. With p at the head at most two
initial abstractions are possible, since any third would persist
in the zero instance. Testing against B,S reaches the free head.
With no head normal form substitution cannot produce the normal
zero. This uses the ordinary head standardization theorem.

This is not yet a statement about arbitrary repeated proofs. A
comparison may supply arguments before the next activated step,
use copies with distinct substitutions, or erase administrative
steps in the course of projection. An exclusion based only on
the trace of a *single* parameterized subterm would miss these.

The [set of chargeable indices](charge-sets.md) gives a sufficient
test that handles arbitrary copying, for example when all supplying
redexes have closed operators. Its application to the one-list decoder
leaves [an injection](charge-obstruction.md). The pulse bound is not
a bound for a proof with unrestricted open contractions. Freeze the
current attempt to infer such a bound from just the outer head trace.
