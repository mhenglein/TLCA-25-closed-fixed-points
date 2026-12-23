# Where the first live child can wait

23 December 2026. #149. Base 400116f. Continue the
[stack test](shifted-stack.md) with no bound on intervening head
steps. Can the two paths be chosen to avoid the hypothesis about
alternation? Test by always taking the first live child. A decisive
success would bound the average number of displays per edge by one
for arbitrary open X. The issue is that an earlier step may have
provided a whole argument containing several future activations,
and the cost of unpacking that argument cannot just be added to
the costs along another path.

Take X with just f free and X =β f X. Number the layers of the unary
trace starting at zero. Use the same notion of supply as in the
previous note, including identities. Write L for the layer, g(r) for
the first live event supplied directly by a live event r, and

    d(r) = L(g(r)) − L(r).

Here d is a delay, distinct from the notation for directed distance
in the linked sources. Live means starting an infinite supply path.
There is at least one such path by
[Open acceleration §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/open-acceleration.md).
No decidability of g is assumed.

## A waiting argument has to be in the binder

Suppose r and t are live and

    L(r) < L(t) < L(g(r)) < L(g(t)).                         (1)

At t the particular copy supplying g(r) is a **literal** occurrence
of r's first operand strictly inside the consumed binder.

Here and below track a particular occurrence by the transfers at
substitution and the result root. Over a display a supply must travel
on a copy of the inserted operand. It cannot travel by the result
root. Even when there is a pending argument, that root keeps the
mark until the corresponding external pop in the same layer, when
the binder mark is lost, or until it is discarded at a display.
Once inserted, an operand has no free variable except possibly f.
Until entered at the head the whole copy stays unchanged. After
entry its root can supply a binder only at the first external pop,
necessarily in the layer of entry. Its internal head contractions
up to that pop retain the root mark, even when the head changes.
In particular at the strictly earlier t we are looking for an
intact copy. It cannot be the whole operator binder, which would
lose the mark at t. An application on the head spine would also
lose the mark by the end of the layer.

Suppose it is in operand j at t. The continuation of t to g(t)
selects an inserted copy of operand one. For j > 1 the two futures
are in different operands. The separation lemma of
[the preceding note](shifted-stack.md#separation-at-a-pending-argument)
gives a live pop of operand two in this very layer, directly supplied
by t. This contradicts (1).

For j = 1, the copy selected for g(r) after the substitution at t
has to be different from the one for g(t). The latter stays intact
until the layer of g(t). Even if the two root marks coincided on
one copy, reaching a binder with that mark would consume both.
Take the former copy up to its head entry. This happens by the layer
of g(r), and at that time the other selected copy is still intact.
Until entry the two copies are disjoint. They started as disjoint
insertions, and no further head substitution enters either one.
Thus the other copy must be in a trailing external argument at
entry. The entered copy has a live future in its prefix and cannot
just be lost as the operator at a display. As in the separation
lemma there is a live first external pop, supplied directly by t,
in the layer of entry. If the g(r) event was internal to the
prefix, continue from it along its infinite path when applying the
lemma. This again contradicts (1), proving the claim.

## Consequences of the shift

Take the shift T from [Open speed §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/open-speed.md#2-transporting-a-supply-of-an-argument).
Use the same finite join in both directions. Fix c large enough
that on each side every event of rank at least c survives to the
common trace, and that ranks change by at most c at matched events.
All sufficiently high events on the later side are in the part
after the initial display. The proof with token sets gives agreement
of supply in **both** directions for matched events. In particular
for a live r of rank at least 2c,

    g(T r) = T g(r),             d(T r) = d(r).

The whole ray from r survives since all later ranks on it are
larger. Conversely any live child of T r and its entire ray have
rank above the reverse threshold and lift to a live child and ray
at r. Order of matches gives the assertion.

* A high live t with d(t) ≥ 2 cannot have a high incoming supply from
  two or more layers earlier. Indeed (1) with r = t and the second
  event T t puts t's selected copy in the strict interior of the
  binder at T t. An incoming edge p to t has a shifted edge from
  T p if p is high. That would be an insertion strictly before t's
  layer, whose interior cannot acquire t's mark before the pop at
  T t. Internal work on that copy can only occur in the layer of
  T t. Here one needs p high as well. The precise assertion is
  exclusion of such **high** incoming supplies.
* Thus along the path of first live children at sufficiently high
  rank two delays of size at least two cannot be consecutive. This
  says nothing about two long outgoing edges on a different path.
* If d(r) > j and r has rank at least (j+1)c, the consumed binder
  of Tʲ r contains at least j pairwise disjoint copies of terms
  beta-equal to its own first operand. For j positive all the
  shifts before the last have rank at least 2c. Apply (1) at
  Tⁱ r and Tʲ r for 0 ≤ i < j. The chosen whole copies are
  disjoint. A newer insertion cannot enter a still untouched
  older copy. An older copy inside a newer one could not be used
  in a strictly earlier layer. Finally use componentwise equality
  of the records under the shift.

In particular suppose that some uniform b bounds the number of such
disjoint closed-apart-from-f occurrences in each sufficiently high
live binder. It suffices to bound the particular occurrences used
above. Beyond a further fixed rank threshold take j = b+1, so every
delay is at most b+1. The sum of two consecutive delays on the path
is at most b+2 by the first consequence. After 2k edges from that
point the rank has grown by at least 2k and the layer by at most
k(b+2). The projection bound on the cost of displaying past that
event and the existence of the rate give

    ρ ≥ 2/(b+2).

Thus excluding even one such occurrence forces unit cost or more,
without an arity bound or a bound on steps per layer. A putative
zero rate demands arbitrarily wide families in arbitrarily high
binders. This argument only gives a lower bound individual to X
if b depends on X.

## Test and limit

Lean 4.33.1 from formal/ with lake env lean --stdin on external
FirstChild.lean, SHA-256
1bd2fd6d4d5bf88d15d722252cbb762e03b6579356aba205bc124b90d9bf5ae2.
FirstChild.shiftBudget, packed and pace pass with only propext,
Classical.choice and Quot.sound among their axioms. These check
the arithmetic for keeping the shifts, using the capacity and
iterating the two-step bound. The head-trace arguments are ordinary
proofs and depend on the indicated projection and separation lemmas.

A graph check on the inference to unit rate fails. Give each layer
i events Bᵢ then Aᵢ, and put edges Bᵢ to Aᵢ₊₂ and Aᵢ to Bᵢ₊₁.
A first-child path gains two per three layers with no consecutive
long edges. This is only an abstract graph. In syntax Bᵢ₊₁ would
have to contain Bᵢ's inserted operand. The graph does not implement
the packaging or explain how to make fresh copies of the binders.
Attempts to add all charges for unpacking, to count a third colour
in the alternating argument and to force literal descent of
successive binders leave this same issue. A subsequent pop may
insert the waiting packet into a new closure. None of these tests
gives the absolute bound for all X. Even that bound alone would
not settle the count for a closed F. Stop this line of counting.
For the classifier the next question is whether release can be
blocked by the age of a demanded field independently of the speed
between fields.
