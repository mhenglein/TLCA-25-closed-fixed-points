# Which costs of a register comparison can accumulate?

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7899866710) · [Checks](../experiments/route-c/register_joins.py) · [Problem](../research/problem.md)

**Result.** In the cyclic example defeating [every ordinal replacement
rank](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/limit-register.md#3-no-well-founded-substitution-saves-even-one-unit),
allow **any** finite initial join of the update with B. The saving at
the protected key in every actual repetition is bounded by the cost of
the update arm **once**. It can work inside the stored payload and need
not preserve the parameter. Under a merger every positive saving
through h is attained exactly at that cost, simultaneously at all
positive repetitions, for the spelling below. More generally a finite test after m updates
bounds the saving using just the last m updates. The trial itself need
not have a clean first field. The test leaves unrestricted returns open.

## A protected comparison independent of the register

Use the two-list version and symmetric gate of
[Free substitutions §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/free-substitutions.md#1-measuring-at-the-first-pair).
Fields G and J have an old input under a wrapper a x. In J the parameter
y in J_y is passed unchanged to both generators and written as the first
field of each new printed pair. Write B = G[Ω], Ω = (λu.u u)(λu.u u),
F[x] = ⟨G[x],J_B[x]⟩. Square brackets mean literal insertion. The gate
call R reaches P before its pair. The pair's first field A* already
contains a R before it installs G[R]. Write d for directed cost to a
common reduct. Only the first side pays. Charge a parallel round once
if a contracted redex has both halves simultaneously closable to I
modulo β. Use the projection and triangle rules there. Put

    h = d(B,A*) = min {d(v,R) | v a raw front of G}.

Call a key template K(z) safe here if h ≤ d(K(t),A*) for **all**
closed substitutions t. B is safe. A second source is

    K(z) = G[X(z)],   X(z) →* ⟨G[X(z)], L(z)⟩,

provided every closed instance opens to this literal pair at its first
weak head binder and has no application reduct in common with R.
The last operand Ω u on a controller suffices, since the gate's final
operands before its binder have binder reducts. L is unrestricted.

Here is the reason for uniformity. Fix t and minimize the size of a
violating join of X(t) and R costing < h. It must be a pair. Move the
head contractions first by [charged factorization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/free-substitutions.md#2-no-loss-on-a-changing-controller).
Restrict to the first field. Complete from G[X(t)] by scheduled waves
and read the surviving a R from A*. A raw front match contradicts h,
and a back releases Ω. Thus it meets the old X(t). Both wrappers
already coincide in the original pair endpoint. Indeed they travel
whole, the local a cannot be supplied, and the common continuation
has a unique source for this surviving a. The closed operands there
give a strictly smaller violating join, with no greater charge by
restriction. This is the first-field version of the cited wrapper
argument. Thus d(X(t),R) ≥ h. Reading G[X(t)] against A* once more
proves safety. This does not assume X(t) fixed or t equal to B.

## Any internal join

Let p be a finite tuple of closed registers. Let Φ(z) be a tuple of
ordinary terms with free variables among z. Fix actual finite paths

    δ : p →* q,                γ : Φ(p) →* q.

Let g bound the scheduled charge of γ across all coordinates. Counting
all individual steps is always sufficient. For a register path π,
Φ[π] performs it in every occurrence of its input, including copies
under binders. Use the actual complete developments of residuals, with
/ denoting projection over the path on the right. Define

    π₀ = id,    πᵢ₊₁ = δ followed by Φ[πᵢ]/γ,    pᵢ = end(πᵢ).

The other side of this same rectangle gives

    Φ(pᵢ) →* pᵢ₊₁  by γ/Φ[πᵢ], at cost ≤ g.                         (1)

Projection may duplicate or lose any of the chosen contractions.
A residual of a free step stays free, and all copies of a parallel
round still fit one round. The inequality holds even if δ costs far
more than g. It is essential to start (1) at Φ(pᵢ), not at pᵢ.

Take one readout T(z) and any fixed σ : T(p) →* c of cost ≤ s.
The observed site cᵢ is the endpoint of T[πᵢ]/σ starting at c.
The opposite side gives T(pᵢ) →* cᵢ at cost ≤ s. Consequently

    d(T(Φᵐ(pᵢ)),cᵢ₊ₘ) ≤ mg+s                                      (2)

for all i,m ≥ 0. Apply (1) inside T and the remaining updates,
scheduling the disjoint copies together. A surrounding context can
erase or copy registers without multiplying this cost.

Suppose for one m there is an **open** join

    K(z) →* H(z) ←* T(Φᵐ(z))

with safe K and cost ≤ e on the K side. The opposite arm is unrestricted.
Use individual lengths for effective bounds. Filling z by pᵢ preserves
the bound since any charge after filling was possible before filling.
Advancing the left argument of d cannot raise it. Thus by triangle

    h ≤ e + mg + s + d(cᵢ₊ₘ,A*).                                    (3)

In particular only one open join is needed. No equality on the
particular initial p could justify the same substitution at this cost.
Earlier c₀,…,cₘ₋₁ are finitely many separate tests. If c is reached
from B, finite bounds on d(B,cⱼ) are available by concatenation.

## Where these are actual sites

Take x = M[p] with an open reduction M[z] to a pair showing a finished
J layout with old child M[Φ(z)] and sites Tₗ(z). Include the first
fields of every exposed auxiliary pair as sites, as well as each
stage and terminal parameter. Leave the trial's first field arbitrary.
Use this opening at p followed by γ in the old child registers and
the independent σₗ at the sites. Call this path a. Use b = M[δ]
giving the very same old child M[q]. Require the usual separate
fixedness evidence and negative trial data.

The paths e₀ = id and eᵢ₊₁ = b followed by (eᵢ/a) restricted to
that child act as M[πᵢ]. Indeed across the open opening a step inside
a closed input passes to precisely its surviving copies by substitution.
It cannot be an opening step, since the opening already runs on
variables. At the child the next projection is therefore Φ[πᵢ]/γ,
and at each site it is Tₗ[πᵢ]/σₗ. This proves the assertion inductively,
up to interleaving disjoint copies. One can keep the J layout as is.

If each site has (3), allow different m and K. Suppose the actual
index k covers e+mg+s and the finite earlier bounds at each site.
Then h ≤ k+d(cⱼ,A*) at every site of every repetition. Under a merger
a minimizing raw front would supply d(x,R) ≤ h−k−1. At an auxiliary
departure, first projection would give d(cⱼ,A*) ≤ h−k−1, impossible.
Thus this trial cannot be minimizing by the [old-route iteration and
negative test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/free-substitutions.md#3-what-happens-to-one-link-in-the-residual-squares).
This is an exclusion on a supplied trial. Adding the test as a new
admission requirement would need an independent coverage proof.

## Two applications and a boundary

* In [Limit register §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/limit-register.md#2-closing-the-cycle)
  take X(y) there, Φ(y) = G[X(y)], T(y) = y and p = B. Safety is
  uniform by the first-field argument. Set m = 1, e = s = 0. For
  **every** δ,γ ending at the same q, the actual threads satisfy
  h ≤ g+d(pⱼ,A*) for all j, also at j = 0. This includes γ reducing
  inside X(B) or its register. The same holds for a positive power
  of this update or of the [single-link update](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/fresh-guards.md#6-the-unrestricted-printer-can-pay-at-every-level),
  using the outermost controller. The earlier clean projections gave
  zero loss on selected joins. The next section gives sharpness.
* Take p = (B,B), Φ(z,w) = (w,G[X(z)]) and T(z,w) = z. For an actual
  instance take the cyclic X above and a separate driver with body
  ⟨G[d d z w t],J_z[d d w (G[X(z)]) t]⟩, abstracting d,z,w,t,
  supplied to itself, B,B and Ω u. The cyclic link makes Φ(p) equal
  to p, so the displayed driver is fixed. Use identity paths in
  coordinate one and any join as above in coordinate two. After one
  update the open readout is w. Under a merger h is positive, so
  w := A* disproves safety. After two it is G[X(z)]. The first two
  actual readouts are B and all later savings are bounded by g,
  since the last first-coordinate step in (1) is empty.
* The [finite shift](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/activation-order.md#2-any-finite-path)
  warns against dropping the open test. Reading the head after m
  tails at an arbitrary input can give A* for every m. At its actual
  initial register the shift can implement a whole minimizing path,
  even when each return is one round. This does not preclude a
  different presentation passing the test.

## Sharp even on all positive repetitions at once

In the cyclic program put the extra X(B) at address zero. Install
the [simple back code](route-c-saving.md#spellings-and-price), using
D₀ = λz.z I (z I), R₀ = λd x.d x x and C_B = λu w.w D₀ I R₀.
These local names are distinct from the gate call R. The level-zero
back U₀ reaches Ω with just one charged round. Supply I to N₀,
giving N₀ I → I I and pay that identity step. Next I C_B N₀ K
reduces to K D₀ I R₀, then D₀ R₀, then R₀ I (R₀ I). Reduce each
R₀ I to λx.I x x and then ω under the binder. After the paid step
no redex on this path has both halves closable to I.

Assume h finite. Take a minimizing raw front Vₖ with a witness
Vₖ →* Z ←* R of cost h. Necessarily k > 0. The level-zero front
must pay at least one before it can meet R, then its remainder
reduces to X(B) which still costs at least h. Thus h ≥ k+1 ≥ 2.
For every 1 ≤ g ≤ h split the witness just after the g-th paid
round at Y. Construct a common register q as follows.

1. From B expand one front at zero and release X(B). From Φ(B)
   expand one back at zero. Both roots now hold X(B). The child
   holds Ω on the B arm and U₀ on the Φ(B) arm.
2. Carry these down with identical fronts at levels 1 through k−1.
   At k take a front on both sides. Its print is Vₖ. The incoming
   tokens now occupy its child. Make the prefix to Y on both arms.
   On the Φ(B) arm run U₀ →* Ω alongside that prefix, aligning its
   sole charge with the first paid round. This gives δ and γ reaching
   the same q with charge g on γ.
3. From A* install G[R]. Take the level-zero front, release X(B)
   and carry R down the same prefix. At k take a back instead.
   Match R with Y using the suffix to Z. Its child back releases Ω
   on the free arm. This gives d(q,A*) ≤ h−g.

Every pⱼ for j ≥ 1 is a reduct of q by the recurrence. Projection
and (3) with m = 1 now force **d(pⱼ,A*) = h−g for all j ≥ 1**.
In particular d(Φ(B),A*) = h as well. The choice of comparison uses
a minimizing witness. It does not construct a merger or show any
saving exceeding the actual trial index.

Run `python3 -B experiments/route-c/register_joins.py`. The finite
β control replaces the lists by a duplicating binary tree and checks
the two-register projections, including one-sided work in an opened
child. It checks 54 opposite paths and compares small contractions
with an independent named reducer. It also checks 90 overlapping
back and front prefixes with stand-in front code. It omits the full
printer. The remaining issue is a minimizing trial with no affordable
finite window, including returns that compute through their register
before exposing the old child.
