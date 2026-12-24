# Route C · All departures after one display · 20 December 2026

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7885512447) · [Problem](../research/problem.md).
For the tagged one-list candidate, a finite comparison changes the
depth of **every** sufficiently late departure by its prefix length
within three. The three are paid once for the whole comparison.
This rules out the [previous abstract tree](route-c-itinerary.md#a-model-with-no-unfiltered-input)
as a model of actual displays. It does not rule out authorized cycles.

Use the ordinary route, gap and projection arguments of
[Release balance §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/release-balance.md#1-the-terms-and-the-paths)
and [Return across prints §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/return-across-prints.md#2-getting-back-to-a-specified-raw-print).
In pure λβ a route chooses a wrapper at each nested finished field.
E(Y) consists of routes displayed by reducing Y to a chain of choices
ending at literal P = D D Q and continuing by its old route o.
Write d for least display depth on the specified route. All maps
use the actual paths and additive labelled completions. Assume merger
so the raw minimum h is finite, h ≥ 15.

## The whole subtree at a display

Fix a display of s at Y of length j, possibly nonminimal. The display
identifies the routes in E(Y) sharing those j choices with E(P).
Indeed transport to its endpoint, restrict at the selected wrappers,
and use the inverse transport after inserting them back. A finished
field forces a choice and work on an existing payload is independent.
More explicitly, the prescribed path transports the entire route
space bijectively. The image of the j-choice prefix is the prefix
of the j exhibited wrappers, since these are the choices of the
transported s. Every continuation there comes from a route at P,
by restriction inside these permanent wrappers. Conversely one can
insert any such continuation. The identification therefore preserves
agreement lengths after subtracting j and sends s to o. It depends
on the specified path. E(P) is a set of routes, not just o.

For **every** other route t in this subtree, with corresponding u at P,

    d_Y(t) ≤ j + d_P(u) ≤ d_Y(t) + 3.                                (1)

Prepend the display for the first inequality. For the other one let
i ≥ j be the common prefix length of s and t. As d_Y(s) ≤ i the
two-route gap gives d_Y(t) ≥ i+h−2 > j. Take a shortest display of t.
Apply [zero-loss early descent](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/meeting-prefix.md#2-finite-data-and-repeated-choices)
j times to the prescribed display and this competitor. We get an
early payload W with an actual remaining path to P and a competing
display of positive depth d_Y(t)−j. Its transport along this path
is u. At j=0 simply take W=Y.

Factor the path W →* P at its weak-head stop with two operands.
The three pieces there reduce separately to D,D,Q, all normal.
The competing path ends at a field binder, so it can take those same
head steps first. Indeed at a redex on the head spine, internal work
cannot remove the outer applications or their head binder. To end at
a binder the path must eventually contract that redex. Move it first,
replaying the work in the body after substitution, the work in the
operand in each surviving copy, and the work in the other operands
unchanged. The additive substitution square gives the **same labelled
endpoint**. Repeat through the chosen stop. No wrapper in an
intermediate term needs to survive these exchanges. We select the
very same wrapper positions at the unchanged endpoint. The path
to P factors by the same exchanges until the remaining work is
internal to its three pieces.
This is the [pending spine argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/spine-addresses.md#4-what-can-be-done-on-a-closed-proof).
Now normalize just those three pieces together. The labelled box
projection of Return across prints §2 costs at most three choices
**on that route**. In particular the three normal forms have the
same inherited weights as on the factored prescribed path, by labelled
confluence. This proves (1). We never normalize P itself. Excluding
t=s matters when the prescribed display has been extended arbitrarily.

## A comparison and its powers

Use a [section](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/return-across-prints.md#5-deciding-a-specified-cycle)
T from Y to X. Take paths X →* C[Z] and v : Y →* Z, where C
supplies ℓ finished choices. Transport forward along v, insert the
choices and pull back along the first path. Let r be the image of s
at Z. For distinct t,s with common prefix length i ≥ d_Z(r),

    |d_X(Tt) − d_Y(t) − ℓ| ≤ 3.                                      (2)

Take a shortest display of r at Z. Prepend the two arms. Both uses
of (1) have the very same tail u at P because the routes meet at Z
by the specified transports. Subtract two errors in [0,3].
In particular i ≥ d_Y(s)+b suffices for b parallel rounds on v.
For a forward reduction alone the change is between zero and three.

For a string of sections the bound holds with total prefix length
and the **sum** of the b's in the sufficient threshold. In fact the
depths of t at *all* intermediate spellings, minus the prefix lengths
inserted so far, lie in one interval of width three. Start with a
shortest display of s. Project it along the next v by the marked
parallel squares. Each round adds at most one canonical opening.
On the earlier display side the old wrappers persist, and the only
work at its literal terminal is either none or that opening, completed
with its old choice. Apply this same terminal extension to every
earlier display. Exterior changes do not enter the retained terminal.
On the new side prepend the arm through C. Thus all displays still
identify the same tail for the competitor by the labelled squares.
Inductively the depth at each earlier spelling is at most d_Y(s)
plus the sum of all b's plus the prefix length inserted by that
spelling. The competitor agrees that far by hypothesis. Apply (1)
at each spelling and subtract the inserted lengths.

Suppose T returns to Y, ℓ > 0 and Ts=s in E(Y). For **every** fixed
t ≠ s in E(Y), even one splitting immediately,

    d_Y(Tⁿt) = nℓ + O(log(n+2)).                                       (3)

The constants may depend on the section and t. After a fixed number
of iterations the agreement is at least d_Y(s)+b. If b=0 apply (2)
to the entire remaining string. Otherwise after a further q iterations
take a block of 1+floor(qℓ/b) iterations, truncating the final block.
Its total forward budget is at most b+qℓ, covered by the agreement.
Each block costs at most three beyond its shift in absolute value.
After the first block the positive q grows by a factor at least 1+ℓ/b
on each full block. This proves (3). The gap already gives a constant
lower error. The upper estimate excludes sustained excess growth
even for departures of arbitrarily high initial cost.

## A failed model, independent of any relabelling

In [the abstract tree](route-c-itinerary.md#a-model-with-no-unfiltered-input)
put s=W forever at X and j=D=6|W|. A display of s would embed E(P)
at this prefix with the **first**, one-sided inequality of (1).
At P there are at least three distinct first choices other than old
with depth ≤ 1+h. Use letters 1,3,4, then M zeros and s.

At X only 3 and 4 can depart at j with depth ≤ j+1+h. Indeed each
departure starts a pad with remaining depth ≥ h. Without an override
the last two complete shared W blocks each charge 2k extra, since
neither is followed by WW. The earlier blocks have unit prices.
An override after the departure puts unit prices up to its own letter
and costs at least j+2+h. An override at the departure gives precisely
j+1+h and requires 3 or 4. The prefix contains no override letters.
Thus no choice of tree isometry can supply this display. The model
still tests the weaker depth and gap inequalities.

[Tests](../experiments/route-c/late.py) sample these children, compare
18,816 block covers with shortest paths and check a limit of the
numerical argument. With b=ℓ=1 and initial agreement d_Y(s)+1, a
scalar excess of 3 floor(log₂(q+1)) passes the width-three test on
every allowed block, since its length is at most q+1. This sequence
is not claimed to come from terms. The next question is whether
an actual authorized cycle can realize the **whole** embedded subtree
at its returning route, including every inexpensive departure.
