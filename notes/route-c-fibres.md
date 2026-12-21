# Route C · How many routes can one comparison budget cover?

20 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7897099490) · [Test](../experiments/route-c/fibres.py) · [Problem](../research/problem.md).
Ordinary arguments in λβ using the [tagged list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#1-a-tag-with-a-known-origin)
and its cited transport results. The full count remains open.

**If P and S merge, even the shortest displays at S require
unbounded comparison costs on the P side**, allowing unlimited work
on S. This rules out turning shortest depth into a uniform budget for
all the corresponding comparisons. In contrast, for each individual
raw print the set of shortest routes is finite if it attains the
minimum across prints. We also get an exact counting procedure below
that minimum minus two, on a promise.

Use the normal generators f,g, protected P and default S of the link.
A display follows one wrapper in each of d nested finished fields
to literal P, then continues along the old choice of P forever.
Count distinct infinite [routes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#2-finite-data-and-repeated-choices)
at the source, transporting along specified reductions with additive
labels. In particular two different paths to one unlabelled term
can give different answers. For a spelling X and route r let

    q_X(r) = least k with X →* Z ⇐ᵏ P carrying the old route to r.

The k rounds are parallel β rounds. Missing costs are infinite.

## A fixed budget gives finitely many routes

Here is the point that needs proof even for one fixed Z. A finite
tree has finitely many slots, but there could be infinitely many
ways to read back **one** slot.

**Head stops.** Fix an open term U and a width bound w. Only finitely
many positions on its deterministic weak head path admit reduction
to a finished stage H of at most w nodes, with arbitrary payloads.
The same holds for such a stage applied to one remaining tail.
Here a node counts one wrapper, and the tail outside the stage
in the second test may be arbitrary.

If there is a hit, fix one path U →* V to such a target of the
chosen kind, of length m in individual contractions. Project the
weak head path over it. An infinite weak head path projects to an
infinite weak head path, allowing stutters. Indeed across one step
keep a parallel family of its residuals. At a head step already in
the family the projected path idles. Otherwise its redex is still
at the head, since the family acts only inside the binder or the
arguments. Contract it there and take the residual family. Infinitely
many successive idle steps would be an infinite development of a
finite family. Iterate this argument over the m steps. The transverse
arrows from the original path to the projected one take at most m
parallel rounds each, including under binders.

At any further hit project its reduction to V′ across that transverse
arrow by the parallel diamond. The corresponding head stop from V
therefore reduces to a term reached in at most m rounds from V′.
Continue to the m full [exterior waves](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#1-the-list-and-the-new-terminal)
from V′. Each wave extends full development, advancing every existing
front and terminal once, developing old payloads and normalizing
indices. In the applied case develop the extra operand separately.
The resulting stage has at most w·3ᵐ nodes. But on the head path
from V each six steps adds a permanent child at the root. Every
completed block preserves all earlier wrappers, even with an extra
argument since the stage never exposes a binder. No reduct of a
sufficiently late stop can give that small a finished stage. This
proves finiteness. It uses growth at the head, which fails for Ω.

**Read back a display.** For fixed X,d,w, only finitely many routes
have displays of depth d with at most w nodes in each selected
field. At depth zero factor at the two-argument head stops giving
D D Q. There are finitely many since X admits a binder reduct.
Each successful stop gives one reading. Its three component targets
are normal, hence their additive endpoints are unique by labelled
confluence. Weak head factorization preserves these endpoints.

At positive depth expose the field binder and its rigid head a.
Factor inside the stage at six arguments. For a nonempty tail
factor at **seven** arguments, the child stage with the remaining
tail as its last argument. These are head stops of the two kinds
just bounded. Indeed factor to the binder head of the target spine
with the operands reducing separately, as in the [early cuts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#4-all-earlier-operands-at-once).
Continue into the chosen wrapper or tail operand, skipping siblings
by taking the seventh operand. Each descent into or past a child
uses at least one node of the finite tree. At a wrapper expose a Y
by weak head reduction, then recurse on this particular Y at d−1.

For clarity, fixing these stops and the continuation at Y fixes the
source route. Head exchanges preserve labels by the substitution
law. The unused components at each stop reduce independently.
Two completions can be joined there with additive labels, finishing
the exterior again. The selected wrapper head is permanent, so
its residual stays the same on both arms. A prefix on the wrapper
or the enclosing tail never enters the selected payload. Apply this
argument from the inside out, using [agreement under completion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/key-feedback.md#4-routes-under-a-directed-bound).
There is no bound required on work in unselected payloads.

Now complete the P arm of a cost-k witness to k prescribed waves
from P, with the same additive transport. Use the parallel triangle
one round at a time, projecting later rounds over the completion
of the first one. At the lone old P use its prescribed opening,
which extends full development. This gives a display of depth k
with at most 3ᵏ nodes per field and literal P at the end of the old
choices. The readback result proves that **{r | q_X(r) ≤ k} is
finite**. This proof does not decide unrestricted reduction to a
given nonnormal target.

## Depth behaves differently

Let h be the least display depth among raw prints, including actual
successor expressions. For a spelling X let N_X(d) count the routes
with a display of depth at most d. A shorter display can be extended
canonically to d. For d+2 < h the following algorithm gives the
exact finite count.

* At zero use the [root test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#1-a-tag-with-a-known-origin).
  Success counts once. Two distinct depth-zero routes would violate
  the [two-route bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/release-balance.md#2-what-happens-after-a-shared-prefix)
  at their first split.
* Otherwise take any one finished field and its early payloads Yᵢ,
  before reducing inside them. Sum N_Yᵢ(d−1) over **occurrences**.
  Each gives a disjoint set by prepending the chosen cut. Conversely
  the [marked early descent](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#4-all-earlier-operands-at-once)
  either retains one of these choices and the exact tail route,
  or gives a raw display of depth at most d+2. The latter is excluded.

This algorithm does not test its own promise. Suppose now P =β S.
Then h is finite and at least 15 by the [threshold estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#4-the-first-exit-of-an-approved-input).

* At any minimizing raw R = B¹⁰[M(t) I], all displays of depth h
  take ten old choices. Any fresh choice would need at least h
  further fields. Hence N_R(h) = N_{M(t) I}(h−10) is finite.
  For the equality use the literal old wrappers, which persist
  independently of all exterior work.
* At S the minimum is h+1. Reach a stage at a minimizing address
  and repeat the minimizing insertion there arbitrarily often.
  Use the same successor expression each time, reducing copies
  separately if needed. Each inserted wrapper has the same
  depth-h continuation available. Any finite number coexist as
  distinct choices in one finished field. Thus N_S(h+1) is infinite.

Every such route at S has finite q. Given its finite display,
open P once per selected field. Build the same ordered tree there,
sending the old input to the selected node. At a node with n
children use zero fronts to keep the input there, or i fronts
and n−i backs to send it to child i, numbered from one. Recurse
inside the child. All off-path payloads in the constructed displays
represent S by the raw link argument and the merger hypothesis.
Join corresponding payloads independently with the enclosing names
free. The chosen terminal is P on both sides. This is the required
comparison. Finiteness at each q now gives unbounded costs even at
minimum depth. The argument gives no lower bound for the **cheapest**
of those routes that contradicts merger. Can the negative trial
exclude even one cheapest route by constraining the position of
the first departure in the prescribed waves?

The test uses identical normal payloads as an adversarial control.
It checks literal front/back paths, arbitrary finite delays in a
sample, the recurrent head Ω and the old-position construction
on finite trees. It does not simulate the self-referential schedule.
