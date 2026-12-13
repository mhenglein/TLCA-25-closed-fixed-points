# Closed maps from collision equations · 13 December 2026

[Issue 98](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/98). Plan: test finite expressions with the input, arbitrary closed constants, F and binary witnesses. Extract the first mixed call turning a nonsettling argument into a settling result. Check actual A047 joins and the injective lift with tracked depths. Separate all sufficiently late cutoffs from arbitrary choices.

## What can be built by composition?

Work modulo pure β on closed terms. Say Z settles for F if some Fⁿ Z is fixed.
A complete history satisfies F xᵢ₊₁ = xᵢ for every i. Allow a finite expression
built from the input, arbitrary closed constants (even chosen after seeing
the history), forward iterates and any number of binary calls v with

    v(t,a) = Fᵈ t = v(a,t),   F a = a.

The depth, anchor and operation may vary per call. An operation cannot
have two distinct anchors, by evaluating at the pair of anchors.

[Routes.lean](../../formal/FrontierResearch/DeedBox/Routes.lean) proves
that every expression represents a closed H. If H preserves distinct A,B
and settles on a nonsettling Z, some actual call at Z has both inputs
different from its anchor, at least one nonsettling input and a settling
output. Indeed if both children settle, descend into both. A settling
iterate has a settling child. Constants are constant and the input cannot
be reached. Unless some binary call has a nonsettling child the entire
expression is constant modulo β, impossible at A,B. The two equations
exclude either argument being the anchor at such a call.

For an injective nonsurjection there is one complete history with a
nonsettling initial value by C015 (use the nonrepeating orbit).
Settlement implies fixedness by cancellation, hence membership in every
iterate image. Thus if each call away from the axes misses even one
iterate image, this history defeats all these expressions simultaneously.
No common image bound is needed. This is the conditional theorem noRoute.

## A direct depth check

For the actual C012 joint substitution, a generation l seed at cutoff N
becomes λr.p(F^(N-l) u) up to β, with truncated subtraction and
p(t) = λs.s t. The tag consumes r. The decoder then adds one application.
In particular the two surviving generation-two seeds of the
[A047 comparison](../../notes/axes.md#a-literal-collision-with-indefinitely-many-different-tables)
give letters F^(N-1) u and F^(N-1) v for N ≥ 2. Injectivity preserves
inequality to the fixed anchor. Two nonempty letters exclude the
one-input image by the ordered comparison. The external decoder gives
F of this result, outside the second image by cancellation. This actual
example has infinitely many fixed classes.

For any joint whose marked generations are ≤ N, increasing N by m
is equivalent to feeding both arguments through m iterates first.
This follows slot by slot. Thus if the later cut excludes settlement
away from the axes, a successful earlier call there must have at least
one argument outside the m-th image. Lean proves remaining, shiftJoint
and shallow with the support condition Within expressed by substitution.
This test alone leaves shallow constants uncontrolled.

## Stronger obstruction for the literal lift (proposal)

**Unverified extension.** The argument from here to the end is a
proposal from [the handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/98#issuecomment-7680246746).
The [review](../../reviews/A069.md) records the disputed simultaneous
slot comparison. The conditional Lean theorem above is independent.

Use the exact [A053 classifier and lift](../../notes/axes.md#one-classifier-suffices),
renaming its H to G. Write O(t) = ⟨G,t⟩. Then

    G t →* ⟨F(L t), K O(t)⟩.

G is injective, misses Ω by the outer pair, and projection L bijects
fixed classes with those of F. Also K O(t) is injective in t on *all*
closed classes. Indeed a nonequality link would require periodic inputs
with equal projection, which the periodic bijection identifies.

**Claim.** Suppose v(x,y) has no other free names and satisfies the two
equations for G at a fixed a with x and y respectively *free*. For
u,v₀ both different from a, v(u,v₀) is outside the (d+1)-st image of G.
Consequently the conditional obstruction above applies even with every
such binary operation available.

The open premise holds for the tracked C012 construction. Replay the
[histories proof](../../formal/FrontierResearch/Probes.lean#L299) with
a fresh variable on the active side. Marking and replay are syntactic.
At an inherited expansion the layer at l converts to the defining
unfolding with layer l+1 by nestChain. Ordinary steps commute with
capture-free substitution. On the inactive side seedBack restores the
original seed since the anchor is the corresponding solution. All closed
parts weaken unchanged. The induction for nestIter uses only the
constant contraction and p(t) R Q →* F t, valid for an open argument.
The final read adds one iterate. For padding use the code of the
padded program throughout and contract the erasing redex after decoding.
This yields d=N+1 at each valid replay cutoff. No ω-rule is used.

### Comparing the two open paths

For a name y relate a term to a projection by following identical
constructors, with one extra option. A spine headed by free y may
correspond to any term convertible to that spine with y replaced by a.
Rename binders fresh throughout. Each related pair agrees modulo β
after that substitution, also locally at every matched child.

A step on either side can be followed by zero or more steps on the
other preserving the relation. Inside a hidden spine use zero steps,
since the free head survives and conversion is preserved. At a matched
redex contract both. Substituting related arguments for a bound variable
preserves the relation by induction, using closedness of a in the hidden
case. If only the projection exposes a binder in operator position
because the operator was hidden, hide the entire application, whose
original head is still y. These cases and descent under constructors
prove both simulations.

Expand Gᵈ x along the right components only, supplying each classifier
argument under its binder, down to x. Do the same for y. Join each
expanded term to the respective projection of v by confluence. Lift
the projection paths to v by the preceding relation, join the two
open reducts of v, and follow the joining paths on both projections.
This gives T with projections U,V reducts of the expanded chains.
U hides y and V hides x. At any first head x in T, U shows x with
the same spine length, and symmetrically for y in V.

### How to compare slots

Use the [A053 slot lemma](../../notes/axes.md#3-payload-slots-at-an-arbitrary-classifier-reduct).
In each projected right classifier exactly one selected slot carries
the original O(next) reduced internally. All other slots and the
surrounding classifier code contain neither free test name. The
placeholder proof there applies to an open next by fresh renaming.

With both chains present the pair, classifier and slot parsing agree
until the selected payload interiors. Indeed no first exceptional
head in T can occur in the rigid pair spine or classifier code since
its own projection would show it. At a stage the visible operator and
pending binder are distinguished by constructor. At a tail the early
operator can reach a binder and a child stage cannot. These tests agree
because at matched operators U and V convert after both names become a,
and the tests still hold after this substitution. A terminal variable
is rigid. Thus recursion on the parser visits the same positions,
stopping at each payload. Away from both selected slots all three
classifier terms agree literally by the first-head observation.
Left components of outer pairs are never tested.

Here are details about scope when changing payloads.

* Remove pending row-seven applications in this parsed skeleton inside
  out, contracting in all three terms. In each projection the opened
  body has one occurrence of its tail variable as final tail. With
  inner pending rows removed, substitution just grafts the argument
  there, retaining the slots of both parts once. The final tail is
  an argument, never an operator. In T additional occurrences can be
  inside payloads only. They change those interiors without changing
  the graft. The simulations persist by bound substitution. This finite
  traversal ignores redexes inside payloads.
* For a closed target b assign a payload M weight zero if
  K(Mσ) = K O(b), one otherwise. Here σ closes ambient names, extending
  by I at fresh surrounding binders. Keep the classifier head variable
  rigid in the syntax. Only the numerical test closes payloads.
  The [weight comparison](../../notes/axes.md#reading-the-changed-right-component)
  still holds. Visible payload conversion preserves the test by
  substitution, list ends have equal weights, a complete block adds
  and subtracts the same weight, and a fresh pending tail variable
  introduced in comparing source descriptions is absent from their
  payloads. Open payloads under the inert head cannot affect any row.
  For the pending-free endpoint the slot substitution formula now
  follows directly by replaying the visible rows and adding the
  changes in exposed children. Thus the new weight equals the old
  source weight plus the sum of changed slot differences. This use
  of σ does not substitute I for the head of a running classifier.

### Descent

First suppose only the x chain is present in U at a matched subtree,
and V there contains neither test name. Then T follows U exactly
except possibly at or inside x-headed spines. A first y head would
show in V. This argument needs no parsing of V. After filling x,y
by u,v₀ and closing ambient names, this subtree cannot equal a.
Induct on remaining chain length. At zero U is x, so T is literally
x. At positive length use the right classifier of U. Only the selected
slot can change. Its inner pair retains the closed first component G
up to reduction, and the second component has the shorter chain.
If the result were a, its right component would equal K O(a).
With target a the old source and old selected slot have identical
weight, since the latter is a reduct of the former's payload.
Thus the new selected slot must have weight zero. Injectivity of
K O forces the closed second component to equal a, contrary to
induction. The other projection of this child still has neither
test name. The same reasoning works with the names exchanged.

Now with both chains at remaining length r, exclude equality after
filling to G^(r+1) z for every closed z. At zero U=x and V=y
cannot occur together. T would have to be x or y, and its hidden
projection would convert to closed a, impossible for the other free
variable. At positive length compare the selected slots.

* If they coincide, the inner pair has G as first component up to
  conversion and both chains continue in its second component.
  Use target b=G^r z. Equality would make the right component K O(b).
  The old source and old selected slot again cancel. Zero new weight
  forces the filled child to equal b by injectivity, excluded at r−1.
* If they differ, use target a. In U the source and distinguished
  slot have weight zero after testing the free input at a, by
  fixedness. The other selected position also has old weight zero
  by local agreement with V after testing both names at a. Each
  new slot has weight one by the single-chain argument on its
  second component. The resulting weight two excludes every K
  output, including the required right component.

In these comparisons the old weights use x=y=a, while the new
weights use the actual fillings. Equivalently first specialize the
old projection at a, then replace the selected payloads. All other
classifier syntax is unchanged. Each descent extends the ambient
closing substitution as above. This proves the claim.

## Scope and checks

If the proposed slot comparison holds, then even if a finite example
with more than one class exists, its
literal lift has the same count and a history defeating every finite
composition of the tracked operations, including ones chosen for that
history. This is a restriction on the proposed construction. It gives
no example of a finite count above one. A general closed H may use
application, abstraction or recursion on the input outside this
grammar. The remaining question is whether such a term can exploit
the finite hypothesis to escape the obstruction. Closed equations
alone do not supply the open simulations used above.

Lean 4.33.1 built FrontierResearch.DeedBox.Routes and leanchecker
replayed it. Of 25 audited declarations 14 used no axioms, six used
propext and Quot.sound, five also used Classical.choice. The open
simulation, classifier argument and concrete instantiations are
ordinary mathematics only.
