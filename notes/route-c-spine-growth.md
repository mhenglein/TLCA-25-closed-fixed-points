# Two closed tests bound the work at every fresh address

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7899330342) · [Control](../experiments/route-c/spine_growth.py) · [Problem](../research/problem.md).

**Result.** In the [two-list construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/fresh-addresses.md#1-the-two-fields)
two closed β equations on the surrounding program suffice for the
changing-base bound, allowing the program to compute the generators. Even
literal forward agreement on **every numeral** instead permits
unbounded costs in one open program. The counterexample allows
arbitrary open reductions. It does not schedule them using a single
fixed comparison. This is an ordinary argument in pure λβ.

## The test

Write I = λx.x, K = λx y.x, K′ = λx y.y and Ω = (λx.x x)(λx.x x).
Use the installed normal generators of the first field. Write B(t)
for G[Ω] with both initial indices replaced by t. In particular

    N_m = λh.h I … I   (m+1 operands),    B = B(N₀),
    s(t) = λh.t h I,                      V(t) = t I C t K.

Both prints have this form with their own normal decoder C. Write
d(U,V) for the least cost from U to a common reduct with V. The
V arm is free. Charge a parallel round once if some contracted
redex has operator and operand simultaneously specializable to I
modulo β. Use the [free exterior steps](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/fresh-guards.md#the-cost).

Let T(z) give N_m and N_n up to β at two closed fillings ρ,σ of
its parameters, m ≠ n. Let H(t,z) be arbitrary with free variables
among t,z. The hypotheses on H are just

    H(κ,ρ) =β B(κ)      for κ = Ω K and κ = Ω K′.                     (1)

Then for **every** finite reduction, before filling z,

    H(T(z),z) →* W(z)   implies   d(B(N_m), W(ρ)) ≤ m+1.             (2)

In particular H can first compute or change the generators. Its
initial term need not be a literal field or a reduct of one. There
is no bound on the number of times H copies the parameter, on its
other uses of z or on the work done under binders.

## From two tests to the free index

We claim H(t,ρ) =β B(t) with t free. At either test continue a join
along cofinal finished forests from B(κ). Each wave opens one block
at each existing stage and terminal and normalizes the exterior
indices and new prints with κ treated as inert. For a base u equal
to t or either κ the indices at depth j are

    u₀ = u,                 uⱼ = λh.u h I … I   (j ≥ 1, j operands).

The print at birth level j reduces to u I I … I C uⱼ K with j
additional identities after the first. These spines remain neutral
apart from Ω loops. The old Ω also loops. Consequently the waves
extend full developments, as in the [open forest calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/key-projection.md#3-replaying-a-comparison-at-a-free-base).
This uses the numeral at the head of each print, including the back.

Replay the path from H(κ,ρ) with the substituted occurrences of κ
reopened to t. They can never supply a binder. The only internal
step repeats Ω. Thus H(t,ρ) reaches this same forest with some
occurrences of κ changed to t. In a finished forest the only copies
of Ω applied to K or K′ are whole base occurrences. The generators
and decoders are normal and the original Ω occurs under the wrapper
head a as its argument. No base occurs inside another.

In either reopened forest **every remaining literal κ persists**
in the sense that any reduct still contains κ. To check one copy,
replace it by a new free name. The waves remain cofinal even with
different names at every occurrence. A stage keeps its index at
the root, a terminal keeps its index in the new terminal, and a
wrapper travels whole. Normalizing a successor keeps the base.
Thus the new name survives every wave. A path losing that κ would
lift to one losing the name, contradicting cofinality.

The two reopened forests have a common reduct by confluence from
H(t,ρ). Continue it to a wave of the second forest. This wave has
no Ω K, so the first forest retained none. Reverse the roles for
Ω K′. Hence the forests reopened every base occurrence. Each is
a reduct of B(t), proving the claim.

## Only the first application can cross the boundary

For fresh h the weak head of T(z) h must be a parameter of z with
some operands. Divergence would survive filling, as would a binder.
A head h would fix one arity for both numerals. Thus T(z) A cannot
reach a binder for **any** A, by substituting A for h on this path
and using confluence with the neutral head. T(z) alone can reach
a binder.

Track the given reduction with a second term starting at H(t,z).
Keep disjoint boxes around every t, allowing a box to enlarge once
to t A. Outside the boxes the terms agree. Inside, the real term
is a reduct of the boxed expression filled by t := T(z).

* Leave work inside boxes on the real side. When a boxed operator
  supplies a binder to a redex, it must be the single t case.
  Enlarge the box to cover this application, swallowing all boxes
  in its operand. The real result is a reduct of its filling.
* Take every other step on both sides. Copy or erase boxes as
  required. When substitution enters a box, the old reduction
  inside it replays after substitution. The inserted argument may
  have its own reductions, which can be taken first in each copy.

We obtain H(t,z) →* U(t,z) and the stated relation to W(z).
Now fill z by ρ on both sides, keeping t free on the U side.
By the free equation continue U(t,ρ) to a finished wave of B(t).
Follow this path from W(ρ), retaining the relation with filling
t := T(ρ). Exterior steps work as before. For a step inside t A
join the current real content with the new filling by confluence.
A contraction in the free term cannot consume a box as its head
binder. This direction does not require T(ρ) A to be neutral.

At the wave, a box is just t, t h or t I. Normalize their real
contents to N_m, the normal form of N_m h or I respectively, reducing index
applications as needed. Outside a print's index the t I case
leaves **all j later operands untouched**. For a bare t in t I
one can do the same first application on the free-of-charge arm.
Starting from B(N_m), make the same exterior forest, normalizing
each new index. At level j the fresh print now starts at N_(m+j).
Supply I and contract just m+1 identity steps. These steps suffice
simultaneously in every print, giving the same endpoint. This proves
(2). The literal changing-base cases of [Fresh addresses §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/fresh-addresses.md#literal-specialization)
already attain m+1 for the corresponding starting field.

## Why every numeral still misses the issue

Let D(t) choose K on N₀ and K′ on each other N_j. One implementation is

    R = λs v.v K K I (s s) K′,
    D(t) = t (λu v.v K K I (R R) K) K,
    H(t) = D(t) B(N₀) B(t).

Indeed v K K I gives K on I and K′ on K. So H(N_j) reduces to
literal B(N_j) for every j. At either probe D is blocked at Ω.

Use T(z) = λh.z (h I), ρ = I and σ = λv.v I. Before filling z
advance just the first branch B(N₀) to any finished reduct Y.
After filling ρ **every binder reduct** of this expression is a
reduct of Y. Weak head factorization puts the selection first,
and it returns the entire untouched first argument. Every reduct
of B(N₀) is a binder. Thus the distance from B(N₀) is exactly
d(B(N₀),Y). This can be arbitrarily large by the two advanced
fronts at deep levels of [Fresh addresses §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/fresh-addresses.md#4-the-price-of-the-new-field),
taking its c arbitrarily large. H and T stay fixed throughout.

## A finite test on one fixed comparison

Use the [prescribed squares](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/key-projection.md#4-uniform-bound-on-the-projected-return)
of the second list. Suppose the two arms a,b lift at parameters z,
meeting at the very same open old child U, with the same finished
second-field layout. Require each site (thread or auxiliary first key)
to be of the form H(T(z),z) passing (1), with m=0. Use one simultaneous
lift, specializing literally to the given comparison by ρ. The second
numeral filling can differ between sites. These are finite positive
certificates given the paths, fillings and joins.

Every repeated path lifts. Indeed the recurrence starts empty and
prepends b to the restriction of the previous path projected over a.
Specialization preserves each chosen contraction, its copies at bound
uses and the restriction. It need never contract a newly available
redex. Complete on the open second-field side by the waves of the
linked proof, retaining the actual old restriction. Each old site
only reduces internally. Each new thread or first key is a copy of
a thread with possible further open reductions. Thus after filling,
**every such site has d from B at most one at every repetition**.
This excludes a source of unbounded savings on that comparison
without imposing a new approval rule. Excluding all comparisons
without such lifts would risk [infinitely many classes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/fresh-guards.md).

The open question is whether one comparison outside the test can
advance unbounded fresh guards. Work in a previously decoded print
and savings at the particular protected target are separate questions.

Run `python3 -B experiments/route-c/spine_growth.py`. The test
checks 984 open endpoints of small print expressions with a dummy
decoder against explicit joins, plus 16 selector inputs, two blocked
probes and 16 prepaid branches. A named reducer checks the steps.
It does not implement the whole list or certify the ordinary proof.
