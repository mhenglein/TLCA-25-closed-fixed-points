# Exact agreement after a displayed route

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7909582465) · [Checks](../experiments/route-c/tail_agreement.py) · [Problem](../research/problem.md)

For the [tagged single list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/meeting-prefix.md#1-a-tag-with-a-known-origin)
a cycle returning a displayed route must eventually copy **every
continuation** unchanged, after inserting its prescribed number of
fields. For powers the depth error is bounded, improving the
[logarithmic estimate](route-c-late.md#a-comparison-and-its-powers).
Different successive approvals have one common tail under a maximum
condition below. These are ordinary arguments. They assume the cited
projection results. They do not prove separation.

## Reading a display

Use the [labelled transport](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/key-feedback.md#4-routes-under-a-directed-bound).
A display of s from X at depth d is a path to d nested finished
fields following selected wrappers to literal P = D D Q, then
continuing by the canonical old route o at P. Each old wrapper is
permanent with independent work in its payload. The display gives
a bijection from routes at P to routes agreeing with s for d
choices. Insert the exhibited choices and pull back by the specified
path. Call it a chart. Extending by k prescribed old openings means
precomposing with old insertion Oᵏ at P. This uses all routes,
including ones without a display.

**Rigidity at the terminal.** Suppose a path from P displays o at
depth j. Its chart is exactly Oʲ.

Mark the initial Δ = D D. On firing it mark the unique recursive
Δ even under the waiting binder. Keep copies distinct under other
steps. Use [finishing without another activation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/terminal-forks.md#2-finishing-without-opening-the-next-call)
on this path. Its endpoint continues without firing a marked Δ to a
display of o at some depth k with a marked terminal. The other side
of that square consists of k prescribed openings and exterior work
only. Indeed after the first forced activation project the prescribed
decoding over the remaining steps. It uses no marked step. On the
prescribed side the surviving marked call lies in the sole old
payload. Repeat there, reducing the bound on activation generation.
At zero activations the call is untouched. Thus the completed chart
on that side is Oᵏ, with the same transport by residual squares.

The first min(j,k) choices match, since both read o. If k < j the
completed P would have to be an exposed field binder. Thus k ≥ j.
No outside mark can enter the selected literal P at j. The final
mark inside it therefore needs a mark already there. The only possible
one is its inner Δ since D and Q are normal. With that redex forbidden
there is no step at all inside P. Hence k = j and the completion did
nothing to any continuation there. This proves rigidity. Merely
finding another subterm with spelling D D would not prove it.

## Comparing two charts at one spelling

Extend both displays of the same s to a common depth m by old
openings. They agree as charts after **four more** old insertions.

First, a version with a path-dependent bound avoids any cut estimates.
Join the two paths by labelled residual squares. Starting from the
second display, the extra work takes at most the parallel length of
the first path. Complete its terminal by the marked argument above,
so its chart gains that many or fewer old insertions. From the first
display the same completion gives a path on its literal P to the
same nested suffix ending in P. Both sides track s. Rigidity gives
the identical old insertions on this side too.

For the uniform bound use the [nested preparation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/nested-cuts.md#nesting)
of the first display through m fields, including the two-operand
stop at the terminal. Keep the unchosen early payloads. Complete
the normal exterior pieces and the terminal's three pieces to D,D,Q
in one disjoint normalization. This gives the first chart. In detail,
factor the given reductions by moving each required weak head step
first, replaying the internal work by substitution. The unused work
in unchosen payloads can be restored independently. Normalizing the
pieces gives the same additive endpoints by labelled confluence.
When boxing the outside context, box the operator of every remaining
application, including those inside unchosen payloads. These payloads
need no normal forms.
These operations preserve the entire chart since the restored work
is outside the selected terminal.

Extend the second display to m+1. Project the preparation over it.
As in the nested cut argument, the head steps do not activate that
terminal. Stage and tail head steps cannot land on its operator
spine, whose two applications both admit abstractions. A payload
head step at one of the first m levels, including the stop inside
the m-th payload, would have the wrong number of enclosing permanent
wrappers to hit the terminal at m+1. For m=0 the head steps at the
root cannot enter an exposed binder. The extra opening avoids using
this argument at equal depth.

Now apply the [labelled box projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/return-across-prints.md#two-projection-details)
to the single disjoint normalization. This gives a common endpoint
after at most three additional old openings on the second side.
More explicitly, normalize the decorated terminal first. At the
first blocked generation j ≤ 3 replace its marked application by a
fresh name, finish the corresponding j prescribed openings and
restore Δ. The old payload is untouched in that completion. The
crossing and internal squares retain the additive transport. Finish
the enclosing fields independently. Thus the result has depth at
most m+4 on this arm, with the original continuation after the extra
old choices. On the first arm restrict through its m matching
wrappers and apply rigidity as before. Extend both to m+4.

## Changing comparisons

A [section](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/return-across-prints.md#5-deciding-a-specified-cycle)
T from Y to X uses X →* C[Z] and Y →* Z, the latter in b parallel
rounds. It inserts ℓ selected fields of C after the forward transport
and pulls back to X. Fix a displayed s on Y and shortest charts
at s and Ts. Write D_Y(j,u) for inserting route u at P after
extending the chosen chart to j ≥ d_Y(s) fields. Similarly at X.

    T D_Y(j,u) = D_X(j+ℓ,u)       whenever j ≥ d_Y(s)+b+4.             (1)

Project the Y display through the b rounds. An opening in one round
costs at most one extra choice, since the next marked Δ is new.
Complete the terminal as above. If the new depth is e ≤ d_Y(s)+b,
the chart at e agrees with the transported extension to e. Prepend
the X arm to get a chart of Ts of depth e+ℓ. Compare with the
chosen shortest chart there by the preceding result. This proves
(1) even when the X arm is arbitrarily long.

For varying sections Tᵢ applied in order, put sᵢ₊₁ = Tᵢ sᵢ, let dᵢ
be the corresponding least depth, and put Lᵢ = ∑_{p<i} ℓₚ. Use one
chart at each intermediate occurrence. The same u survives every
comparison up to n if

    j ≥ max_{0≤i<n} (dᵢ + bᵢ + 4 − Lᵢ).                              (2)

This follows by (1) at j+Lᵢ. In following a transfer itinerary these
sections insert choices, so apply them **backwards** from the later
visit. The bᵢ are costs of the actual sections, including intervening
decodings when those are composed in. No common bound for arbitrary
itineraries follows.

For displayed u ≠ o the [whole-subtree estimate](route-c-late.md#the-whole-subtree-at-a-display)
gives, for the successive transported departures tᵢ,

    d_P(u)−3 ≤ d(tᵢ) − (j+Lᵢ) ≤ d_P(u).

Thus one interval of width three covers all errors. For a displayed periodic itinerary compose one period
to obtain a return T with Ts=s and ℓ>0. For any displayed t ≠ s,
after a fixed number p of repetitions Tᵖt agrees with s through
j=d(s)+b+4 choices. Write Tᵖt = D(j,u). This u is displayed by
restriction, and u ≠ o. Equation (1) now holds indefinitely. Hence

    d(Tⁿt) = nℓ + O(1).

In fact the errors for all n ≥ p lie in a single interval of width
three. The [scalar logarithmic example](../experiments/route-c/late.py)
therefore cannot describe such a cycle. The open case includes cycles
satisfying exact agreement, and varying visits for which (2) grows.

Run `python3.12 -B experiments/route-c/tail_agreement.py`. A small
two-pass code uses the actual D, extra unmarked D D, pending
activations and discarded copies. Two reducers check twelve runs.
The 4,096 threshold checks concern the composition of (1). Neither
test implements the full list or proves the projection lemmas.
