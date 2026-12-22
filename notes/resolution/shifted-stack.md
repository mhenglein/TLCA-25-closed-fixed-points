# A long supply across repeated output layers

22 December 2026, #149. Base fe199ea. Return to the universal side.
The obstruction is the unrestricted speed of a fixed term on a free
function. Arbitrarily fast terms in the sense of
[Open speed §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/open-speed.md#1-observation-and-cost)
would force a zero rate at some member of every finite exhaustive
fixed set. A general lower bound would exclude this route to that
conclusion. Neither rate statement alone is the desired dichotomy.

Take X with X =β f X, f free. Use the infinite unary trace, token
supplies and bounded shift from
[Open acceleration §§1-2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/open-acceleration.md).
There is no bound here on the number of head steps in a layer.
A supply across two or more layers carries a second, shifted supply
through a pending operand at the destination. Determine which operand
can do it. In particular test whether an early slot can move to a
later position without precluding an infinite continuation of the
original chain. Try to force a path of at least one supply per layer
or find an accelerated return. Test on a queue of intermittently
used calls. If the test only locates a delay in a different part of
the stack, stop that inference and retain the precise obstruction.

## Separation at a pending argument

Call a head event live if it starts an infinite path of supplies.
Include identity binders in this definition. At any finite time say
that an occurrence carries a live continuation if its root has a token
which will reach a specified later consumed binder by that occurrence,
and from that event we specify an infinite path of supplies. In this
description choose the actual copies along the transfer. Equivalently
put a fresh mark at just this position, with the ordinary rules for an
old token, and ask that it reach a live binder. This convention avoids
crediting a different copy of the same mark.

A weak head state has a head and a list of pending arguments. A pop
takes the head binder with the first argument. The pop of a later
argument, if it occurs, comes after the intervening head work and
takes that same untouched argument. Two successive such pops are
related by a supply. The earlier result has the earlier pop's mark on
its root, and head computation inside that result retains the mark at
the root until a binder takes the next argument.

**Separation lemma.** At a pop, if one live continuation is inside the
first operand and another in its operator or one of its other operands,
then the pop is live. A continuation carried by the consumed binder
itself suffices immediately. More generally, if there are two such
continuations in distinct entries of the head and argument list, all
pops down to and including the last of those entries are live.

First consider a cut between the current prefix and a pending argument
with continuations on the two sides. The argument must be consumed
in the current layer. Otherwise head observation displays f with
the untouched remaining argument, losing the prefix and all continuations
through it. Any live event already reached from that prefix before
the pop has all its future marks in the current prefix too, since
computation there cannot change the pending arguments. Thus at the
pop there are still two continuations, one in the operator and one
in that argument. This includes the case where the operator itself
has just the marked root. There is a supply path to the specified
pop from the previous pops of this list.

It remains to consider the two continuations at this last pop. If
the operator is not itself the target, the two selected futures
go via the body and via an inserted copy, respectively. Follow the
latter copy until the computation enters it at the head. This
must happen, since until then no binder from within it is consumed.
The copy is closed apart from f, and has not been reduced internally.
If other copies have already been entered, select the one on the
path to the specified event. The other continuation cannot be inside
this copy. No mark in the body can cross into the interior of a
closed inserted term before it is entered. An old mark from the
variable or application can be on its root. If this is the chosen
continuation, the pop's own token is there as well and will reach
the same live binder, proving the result. Otherwise that continuation
must be in a trailing argument when this copy is entered. Marks on
the enclosing application spine alone cannot supply a future binder
except through the result after consuming the corresponding argument.
For this last possibility take that application's argument as the
cut, retaining the spine mark on the application itself.

In the spine-mark case, if the application is consumed, the pop
at that position is reached by supplies from the pop that inserted
the copy. Its token inherits the very same future as the old
application mark at the result root. If the application survives
as the display, that mark is lost. For the trailing-argument case
use the preceding cut argument again. The entered copy must first
produce a binder with at least one external argument waiting. Its
first such pop is supplied by the pop that inserted it. Continue by
supplies to the pop of the indicated trailing argument, again with
two continuations in operator and operand. Thus either a live event
has already been reached by a nonempty path, or we repeat at a
strictly later pop reached by such a path. Infinite repetition itself
gives an infinite path. This proves the lemma.

The proof uses the locations of future marks, not the mere existence
of two tokens of different dates. A dead token in an unused argument
would not justify taking a pop. Under head computation already
performed, a marked node of an unevaluated operand is traced as a
whole until that operand is entered. External substitutions into it
would invalidate this argument. They do not occur on the unary trace
under consideration.

## Alternating targets

Here is a quantitative version with no arity or layer-size bound.
Take m ≥ 4 target events t₀,…,t_{m-1}, in strictly increasing
**layers**, with the actual supplies

    tᵢ →ₛ t_{i+2}              (0 ≤ i < m−2).

Assume also a supply to t₁ from a layer strictly earlier than
t₀ whose occurrence at t₀ is in a pending argument. Then there is a path of at least m−4 supplies
from t₀ ending no later than t_{m-1}. In particular the path need
not stay within the two given rows of targets.

First a location observation. At tᵢ the token for t_{i+1} must be
in a pending argument, with the indicated choice of copy. At i=0
this was assumed. For i≥2 the binder at tᵢ is supplied from
t_{i−2} over a display. The strict interior of that binder cannot
contain a token from t_{i−1}. Indeed the supply over the display
must use an inserted operand. It is closed apart from f and
the mark on its root must survive until the first external pop.
Work inside the entered operand before this pop is in the layer
of tᵢ, strictly later than t_{i−1}. A mark on the consumed binder
root is lost. A mark on the application spine itself cannot travel
over the next display. This proves the observation at i=1 too, using the earlier
supplier of t₁ in place of t_{i−2}. Only use the observation where t_{i+1} exists.

Use two colours for even and odd. At a cut just before a pop r keep
the next target of each colour, including the pop itself if it is
a target. Require one target carried in the operator and the other
in the first operand by the selected copies. Here a target at the
binder itself counts as carried there. Write i for the number of
targets strictly before r. The value of the cut is

    i + [the earlier remaining target is in the operator].

Initially if the t₁ mark is in a later pending argument of t₀, go
by successive supplies to that argument's pop. The mark for t₂
is on the prefix side, since no earlier pop can mark an untouched
trailing argument. This cut exists by the same prefix argument as
above, needing only the two targets t₁,t₂, both strictly later.
It has i=1 and value 1. If t₁ is in the first argument, start at
t₀, with i=0 and value 1.

Consider a cut with i+4 ≤ m. Call the two sides O (operator) and
D (operand). Follow the selected copy of D to its first head entry.
Only an O target can have occurred before entry, and at most one by
alternation. This includes a possible target at the starting pop.
Follow the next O mark if one was used. Until entry no mark from
outside can reach the strict interior of this copy.

The O mark must at entry be in a trailing argument. For clarity,
the alternatives on the root of the copy or on the application
spine require some care here. Such a mark, if used, reaches a pop
of an external argument of this copy **in this very layer**. The D
target, if earlier, cannot be in a distinct earlier layer. If the O
target is earlier, the D mark at that O pop would still be in the
operator prefix, since during all the internal work the remaining
external arguments were untouched. This contradicts the location
observation. If instead the external stack is empty or the relevant
application is retained as a display, the O mark would be lost.
These exclusions concern the actual chosen occurrences, even if a
different copy carries the same token.

Follow supplies from r to the pop s of that trailing argument.
The first external pop is supplied by the root of the entered copy.
Later pops follow by the intervening results as before. They must
occur. If the D target is reached inside the prefix, its next target
is still needed and no mark from it has reached an untouched
external argument. Losing that prefix is therefore impossible.
Before s, starting at entry, only a D target can occur and at
most one. At s the O continuation is in the operand and the D
continuation in the operator. They have switched sides.

The four possible increments are as follows. In each row the cost
in supplies is at least one.

| Targets before s starting at r | Earlier at r | Earlier at s | Increase in value |
|---|---|---|---|
| neither | either | opposite | −1 or 1 |
| O | O | O | 1 |
| D | D | D | 1 |
| O then D | O | D | 1 |

In the middle columns O,D denote **position at that cut**, with
the colours exchanged at s. The starting allowance is one. Repeat
until fewer than four targets remain. Each move reaches a later
pop and does not pass all the remaining targets, so there are only
finitely many moves. At the end the value is at least m−3. This
proves the bound. The same proof on all finite prefixes works for
two infinite alternating rows.

### Consequence on a shifted trace

Use the shift threshold c of Open acceleration. Suppose

    a₀ →ₛ a₁ →ₛ … →ₛ a_k

is a path starting above c, with every gap at least two layers.
Alternate a₁, a₁′, a₂, a₂′, …, a_k, a_k′. The first shifted
supplier a₀′ is strictly between a₀ and a₁ in layer number.
The location observation at a₁ applies, so this gives a path
from a₁ with at least 2k−4 edges by the layer of a_k′. The usual
rank rules now give a lower bound of rank(a₁)+2k−4 on the maximum
rank through that layer. In particular k ≤ 4 if that maximum is
at most rank(a₁)+k. If a_k has maximal rank through its own
layer, the possible increase in one extra layer is bounded by the
constant in the backwards shift, once above threshold. This still
bounds k for a path gaining just one per edge to that maximum.

For an infinite path of this form at layers nᵢ we therefore have

    ρ ≥ limsup 2i/(nᵢ+2).

Use the lower bound on the cost of displaying nᵢ+2 layers and
the existence of the rate. For example a ray with all late gaps
exactly two already gives ρ ≥ 1, regardless of the number of other
head events or arities. The queue of period two in Open acceleration
does have an independent faster chain. That extra chain need not
be supplied as a hypothesis here.

A direct shift producing earlier arrivals inside the same layer
does not satisfy the hypotheses. A path with a mixture of very long
and short edges, or a sparse path with gaps tending to infinity,
need not give the needed lower bound by this argument. The next
question is whether one can combine shifted paths around those gaps
while retaining the count of live transfers.

### Test

Lean 4.33.1 from formal/ with lake env lean --stdin on external
Braid.lean, SHA-256 ccca51b5cadbc895f75447de5829c1ef22571a42b6a2334978b2878a9746465d.
Braid.gain, enough and peak passed, using propext and Quot.sound.
These check the four cases, iteration with the stopping condition
and the arithmetic for the bounded path. The tracing lemmas and
their application to lambda terms are ordinary arguments, not
Lean theorems. Dependence on the earlier shift lemma remains.
