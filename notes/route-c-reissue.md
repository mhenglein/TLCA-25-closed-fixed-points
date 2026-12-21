# An immediate first disagreement at a minimizing print

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7897606316) · [Controls](../experiments/route-c/reissue.py) · [Problem](../research/problem.md).
Ordinary proof for a **modified** [tagged list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#1-a-tag-with-a-known-origin).

**Result.** There is a total schedule with at most two closed fixed
classes, still P and S. If they merge, choose an instruction minimizing
padding plus display depth. At every such instruction a shortest
display takes at most one indicated choice before it differs. In
each minimizing row we can choose a minimizer where **every shortest
display leaves immediately**. The alternative must be there in the
first prescribed field. Its early input must be far from every raw
print. The position of this field in the original row remains unbounded.

## Schedule and coverage

Keep B, P, S, the ten literal layers and the normal guarded decoder.
Use one row i per proposed [negative certificate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#2-finite-data-and-repeated-choices)
including its two arms x →* E[U] ←* B[x] and the restriction x →* U.
Write A ≥ 1 and b ≥ 0 for parallel round bounds on the first arm and
the restriction respectively. Verify the finite data as there. Failed
rows and all backs use default S.

In a successful row start with y₀ = x. Follow the indicated choices
of its infinite repeated route α, using the first arm and then the
repeated squares starting at U. At step t let yₜ reduce to the
current prescribed input. Follow this path by the next field exposure
and take the [early cuts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#4-all-earlier-operands-at-once).
Keep the indicated early payload as yₜ₊₁ and its reduction to the
next prescribed input. Retain the other early payloads W and the
paths W →* Z to their final values in this field. Each such Z has a
path from a raw print, by the right arm in the first field and by
persistence or fresh birth in subsequent squares. Keep local names
free. This indexing starts one step before the walk on U in the link.

Fix deterministic choices throughout. Every finite prefix is effective
from the accepted paths alone. Use labelled residual squares, completing
the exterior from the finished side. Factor the resulting finite
paths to get the early cuts. The stage and tail blocks need no
payload evaluation. In particular this procedure never has to wait
for a new decision by the printer.

Use a computable pairing of i,t for the address. On the front put

    input = yₜ with all free names replaced by Ω,
    padding N(i,t) = Hᵢ + floor(t/2),          Hᵢ ≥ i+10+b,

where Ω = (λu.u u)(λu.u u). Defaults may use address plus ten.
One may raise Hᵢ computably on the checked data as below. Install
the normal templates by [syntax recursion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#5-a-computable-test-for-the-threshold).
Every yₜ is openly equal to x by the retained paths. Thus all inputs
are fixed before the link argument. Every print represents S by
opposite expansions. At t = 0 every closed fixed x outside P still
gets its original certificate and is therefore S. This proves coverage.

This schedule specifically replaces the old lower bound by numerical
address. There are still only finitely many addresses below a given
padding, effectively bounded. We do **not** import results requiring
N ≥ address, such as the address bound in [the finite-target test](route-c-normalization.md).
The [threshold proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#5-a-computable-test-for-the-threshold)
only uses that the layers are literal and the normal decoding loses
at most five choices. Write δ for shortest display depth to literal
P and h for the minimum on actual raw prints. Thus

    L = min (N + δ(input)),         L+5 ≤ h ≤ L+10,       δ(S) = h+1.

A merger is equivalent to finite L. Every display from S stays in
its class, and canonical openings of P are cofinal.

## Which choices survive?

Closing with Ω preserves display depth exactly. A step on the filled
term is either a self-loop inside an inserted Ω or comes from the
open syntax. A filled name never supplies a binder. Mark all copies
when replaying a path backwards to the open source. In the final
display no marked Ω can occur in P, the normal generators, the tag
or a normal numeral. Nor can it straddle an exterior edge. The only
exterior binder heads applied there are the specified generator heads,
neither of which is λu.u u. All surviving marks are in unrestricted
payloads. Reopening them keeps the display. Use open paths below.

The two directions of early descent matter. Any depth-d display
from yₜ prepends to a display of depth t+d from x agreeing with α
through t choices. Finish the retained exteriors independently of
the chosen operands. Each choice is the indicated one by transport
through its own cut. Conversely, agreement through t choices in a
display of depth at least t gives that tail from yₜ without extra
depth by [marked descent](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/return-across-prints.md#two-projection-details).
These assertions use the same sequence of prescribed paths, with
additive labels. Neither identifies routes just by their endpoints.

Suppose L finite. No default minimizes. In any minimizing row
h ≥ Hᵢ+5 > b+3. Hence at x every display continued canonically
has first difference k from α **strictly before its depth**.
This is the [two-route inequality](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/release-balance.md#2-what-happens-after-a-shared-prefix)
applied to the display and its shifted copy. The negative certificate
excludes α itself. In particular yₜ cannot reach P at depth zero,
since prepending would give agreement for all t choices.

Let d = δ(yₜ) at a minimizer. If a shortest display follows l
more indicated choices, then l < d by the same argument. Descent
gives δ(yₜ₊ₗ) ≤ d−l. Two choices save two while costing one, a
contradiction. One choice costs at most one and so yields another
minimizer. Choose the largest minimizing t in this row. It exists
by the padding bound. Now even one indicated choice is impossible.

## Cost of the first alternative

Put N = N(i,t) at that latest minimizer. A missing choice would
give a raw display of depth at most d+2 by marked descent, whereas
h ≥ N+d+5. Thus there is an actual unselected early W with a
display of depth d−1. For **every** raw R and every join

    W ⇒ᶜ V ←* R

we have c ≥ N+6. Indeed transporting the display over c parallel
rounds and prepending gives h ≤ d−1+c. This includes the recorded
W →* Z. One can use the open W or its Ω closure. The latter's
display and its comparison are closed after filling the local names.

More generally at the cut t+u ≥ 0 put a = −u A for u < 0 and
a = u b otherwise. Whenever a ≤ N+2 an alternative is already
present there with corresponding price ≥ N+6−a. Start with the
lifted display of depth t+d and first split t. Use the
[forward and inverse shifts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/route-discrepancy.md#3-earlier-splits-force-their-own-witnesses)
to move the split to t+u at depth ≤ t+u+d+a. Descend through the
shared choices. A missing exit would give h ≤ d+a+2. Apply the
preceding calculation to the resulting early operand.

For any prescribed computable finite f on the initial checked data,
before choosing Hᵢ, one can force the latest minimizer beyond f.
Compute the cuts through f and raise Hᵢ above every recorded W →* Z
length there. This uses no promise on the totality of the printer.
The immediate split thus does **not** bound how much earlier work
was done. The remaining issue is whether the repeated comparisons
can produce these expensive alternatives at late cuts with every
row subject to the negative test.

The [deferred stream control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#5-a-late-split-with-just-one-unfiltered-seed)
illustrates the limit. Its no-fresh-exit cost after t continuations
and k additional ones is k+21+max(2n−2t−2k,0). Adding floor(t/2)
moves the minimum to k = 0 at the latest minimizing t, which is
n+1 for even n and n for odd n. The control uses an unfiltered
seed. It tests the pricing step only, not the full schedule.
