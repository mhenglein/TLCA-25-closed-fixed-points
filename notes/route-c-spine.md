# Expensive joins with the wrong final argument

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7897813614) · [Controls](../experiments/route-c/spine.py) · [Problem](../research/problem.md).

**Result.** In the [early-input schedule](route-c-reissue.md) a
single certified row can force cost ≥ st+1 against **every** raw
print at an alternative at cut t, for any fixed integer s ≥ 1.
Even arbitrary normalization batches at price three are allowed.
The work uses the actual D D. The same comparisons cost **zero**
under a more selective necessary test below. They cannot witness
a merger. This is an ordinary argument in λβ.

## A test using the applications above a redex

Use [Meeting prefix §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#1-a-tag-with-a-known-origin)
throughout. A display follows finished wrappers to literal P = D D Q.
Count a parallel round as one. Allow a single contraction at zero
cost in any of these circumstances, reading application to the left.

* The redex has at least two further arguments on its operator spine.
* It has a further argument V with no substitution instance reducing
  to Q. In particular a closed V with no normal form suffices.
* It is at the root, or the immediate argument of a permanent free
  head a (also under a field binder which will never be supplied).

In every case projecting the step along any path to a display cannot
touch its terminal. In the first two cases a surviving redex retains
the indicated applications. None can fire over the pending redex,
and copies take their arguments with them, up to substitution and
reduction. At the terminal the only redex D D has just one argument
Q and then either the root or an enclosing wrapper a P. In the last
case the redex cannot acquire even that one argument. Coincident
steps have no residual. Complete the exterior again, retaining the
chosen wrappers. Thus display depth does not increase. This augments
the [specialization test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/stored-keys.md#1-the-price-and-a-serial-test)
by testing the surrounding applications even when both halves are D.

In particular at the latest minimizer of [the schedule](route-c-reissue.md#cost-of-the-first-alternative)
the relevant early W must still cost ≥ N+6 to **every** raw print
with these steps free. Indeed a depth d−1 display transports to
depth ≤ d−1+c at a join of price c, whereas h ≥ N+d+5 for the
least raw depth h. The same argument allows internal [box
normalizations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#3-the-terminal-in-a-normalization)
at price three. The next example separates these tests.

## Two actual approvals

Use I, J, C, K₁, D and the installed B as in Meeting prefix. Put

    c(u) = λp.p D u              U = λr p.p D (r r)        w = U U
    Q* = λj c k i.k I (λv.I) (λe r u h.h (r (λp.p e u)))
    Z(u) = D D Q* u              z = Z(w)
    R = λr v h.B[r r v h]        Y(v) = R R v Ω.

Here Ω is the usual self-loop. The normal Q* differs from Q at
the head variable after the four binders. Its first traversal on
J,I,I,I returns I and the second on J,C,K₁,I returns the final
four-place function. Hence by head steps

    w → c(w),       Z(u) →* λh.h (Z(c(u))),       Y(v) →³ B[Y(v)].

First approve Y(Z(c(w))) by that direct opening. At any repeated
cut its last argument stays Ω until the binder appears, so no
two-operand stop can have last argument reducing to Q. Choose
its t = 0 address j and write l = 10 + its padding. That raw
front reduces to Bˡ[Y(Z(c(w)))]. This needs no later row.

Write Cⱼ[p,v] for the [j+1 front expansions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/instruction-order.md)
at the old slot of B[v] with p substituted for print j. Earlier
prints stay raw. Write y·n for y applied to n copies of I. Set

    L = λv.B^(l−9)[Y(v)]
    T = λr y h.Cⱼ[B⁹[y L], r r (y·s) h]
    X(y) = T T y Ω.

Approve X(z). On the left take the three heads and reduce
z L to B^(l−9)[Y(Z(c(w)))], and z·s to Z(cˢ(w)) in the child.
On the right expose Cⱼ, decode print j as above and expand w
s times in the old input. This last path is b. At the next
comparison the seed has s more c layers. In general replace w by
c^(st)(w) in the left calculation. These are residual squares:
the seed steps copy to both uses of y and commute with the head
calculation, which passes the seed once under each new c. On the
child the s new outer layers precede the st old openings in the
seed, giving the same c^(st+s)(w) with the projected labels.
In particular the paths from the initial child add st layers
by opening the seed there.

Take the three controller heads first at each early cut, before
doing the register work. The literal field is already finished.
This gives X(z·st) and its early alternative

    Wₜ = B⁹[(z·st) L] →* Bˡ[Y(Z(c^(st+1)(w)))] ←* raw front j.       (1)

Indeed the next child appends s more I arguments. The remaining
path first consumes the earlier ones. Starting the negative walk
at the old restriction instead simply starts with cˢ(w).
All these X calls retain last Ω until the field binder. This
supplies the negative checks through any finite required walk.
We use the displayed choices of squares and cuts, which are
effective uniformly (one may prioritize this syntactic template
with the given paths). No claim concerns every factorization.

## A lower bound even with normalization

Allow ordinary parallel rounds and arbitrary internal normalization
of a box decoration followed by erasure, at prices one and three.
Here the extra free contractions from §1 are **disabled**. Consider
any join Wₜ →* V ←* raw. Follow the nine old slots in V using
[unfinished projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions)
with [six and four arguments](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/delayed-register.md).
At each match the opposite is either its next old payload or a
new raw. All raws start with ten literal B layers. Hence inside V
the reduct of (z·st) L must be an abstraction.

For clarity this use also tracks charges on the actual left path.
At each B[M] replace closed M by a fresh variable x in a x.
The external path replays, since a is permanent and M only
reduces internally. In the unfinished projection factor this open
path, then fill its surviving occurrences as at the original
endpoint. At a stage with at least two arguments left, the
wrapper strips independently. At one argument open the pending
tail binder and read the old wrapper in the first child. A
nonempty tail splits since its operator has no abstraction reduct.
The old match thus picks an actual x position with the filling
from that path. Repeat inside the filling. Along one surviving
copy a parallel round restricts to a parallel round. A boxed
normalization restricts to internal normalization with inherited
boxes, since the payload is closed and protected throughout.
This avoids charging for any rearrangement of the head steps.

Mark only the initial D D in z, at generation zero. Its contraction
marks the new r r after substitution at generation one higher.
Copy and erase marks with their subterms. The halves are normal.
In a parallel round a surviving lineage advances by at most one.
In a box normalization it advances by at most three: as in the
[terminal calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#3-the-terminal-in-a-normalization),
after the first contraction the two halves come from the right
one. After that only the two r sites in that right body and
inherited root boxes can block them. If four contractions occur
on a lineage, every subsequent operator on it is unblocked.
It cannot survive in an internal normal form. This bound concerns
only survivors and allows arbitrary work on erased branches.

Conversely every binder endpoint of (z·n) L retains a mark at
generation ≥ n+1. Factor the path to that very binder, keeping
the generations. Equivalently use constants mᵢ for marked D D
with the head rule

    mᵢ → λq.q J I I I (q J C K₁ I D (mᵢ₊₁ q)).

Head factorization still works: an exposed constant has no
internal steps, and disjoint argument steps commute with its
opening. Ordinary substitution copies the indexed constants.
The deterministic prefix to the first binder consumes n identities
and then L. It leaves B^(l−9)[Y(mₙ₊₁ Q* c^(n+1)(w))].

To see that some mark survives, truncate far beyond the finite
remaining calculation. Replace the first unused high generation
by a fresh p and earlier ones by the displayed bodies recursively.
Marked steps become identities. If no mark survived the endpoint
would lack p. But the truncated register reduces to a nest of
λh.h (−) ending at p Q* applied to the updated seed. Every reduct
of this nest keeps p. So does the surrounding Y and its B layers:
the successive literal openings Y(v) →³ B[Y(v)] with exterior
waves and full developments of the register are cofinal. Indeed
each wave extends a complete development, including work inside
the two R bodies, which can be done in the new exterior and the
two recursive copies. Every wave keeps v up to reduction at the
old call. Thus no reduct can have lost p. This contradiction
proves survival. Taking n = st proves the claimed lower bound.

## Why it buys no shorter display

In (1) use just the head steps at (z·st) L. Until L is supplied
it stays last and is closed with no normal form, since it
contains a literal field with a stage taking front blocks forever.
A head contraction with one further argument thus has L there.
With more arguments it is free anyway. With none it is directly
under the permanent wrapper. After supplying L its application
to the next register also contracts directly under that wrapper.
Hence the whole left side has price zero with §1 enabled.
In particular δ(Wₜ) ≥ h regardless of separation. No such
alternative can witness the immediate departure at a minimum.

The [script](../experiments/route-c/spine.py) tests head calculations
with literal D, and interleavings, guard patterns and erasure with
a smaller register. It does not implement the installed schedule.
The open issue is whether a winning comparison can force expensive
steps **after** allowing the spine test, with Q itself still
possible at the terminal. The fixed count remains open.
