# How many arguments must accompany a recovered input?

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7922068076) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/hidden_trace.py)

**Any prescribed finite bound on the arity can be defeated while
preserving the entire periodic action of any closed F.** This applies
even to injective presentations and observers reading *all* older
arguments of a completed call. Thus if a finite nontrivial count
exists, that count occurs beyond the reach of every such bounded
test. There is also an infinite injective example with no reading
at any arity. These are informal arguments in pure λβ.

## Exact shift

Use the [trace game](route-c-trace-width.md#reading-a-path). Start
with a closed context on Fⁿ z, with only z free. At each turn fix a
representative up to β before the challenger sets an arbitrary finite
lower bound. Pick a completed push longer than the bound. Restart with
any closed program on the inlined operator, operand and entire older
stack. A win requires a finite stop on every play. For a set A of
natural numbers, allow stopping at a term β-equal to z applied to
any number of operands in A. Write Read(F,n,A) for existence of such
a context and winning strategy. Choices need not be computable.

Use the [periodic presentation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5fbff0e2b44c0969bace4faf0c99d95c00b863cb/notes/cross-readings.md#1-the-presentation-and-its-count)

    K = λu v.u,     ⟨u,v⟩ = λp.p u v,     H x = ⟨F(x K), J(x)⟩.

For every n ≥ 1 and every A we have

    Read(H,n,A)   iff   Read(F,n,{s : s+1 ∈ A}).                     (1)

Recall why H preserves the count. The literal list J prints every
pair of H-periodic inputs with equal first projections, using finite
proofs, with diagonal fillers. Numerical self-reference builds H from
the proposed enumerator index before testing proofs. The list links
give equal H images on each printed pair. Iterate to a common return
time to get equality of the inputs themselves. Thus the
[list kernel](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5fbff0e2b44c0969bace4faf0c99d95c00b863cb/notes/finite-without-return.md#reading-a-finished-forest)
makes J and H injective. Projection separates periodic inputs and
intertwines the actions. For Fᵈ y = y with d positive take a fixed
point r of λv.(Hᵈ ⟨y,v⟩)(λu w.w). The pair ⟨y,r⟩ returns at d.
This gives a bijection on periodic classes preserving every return.

## Hiding an input in the list

Use [the literal generators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5fbff0e2b44c0969bace4faf0c99d95c00b863cb/notes/finite-without-return.md#2-normal-generators)
fₐ,gₐ with receiver a. Write Wₐ = fₐ fₐ gₐ, Rₐ = gₐ fₐ gₐ and

    B(a,t,Y) = Wₐ t Y (Rₐ t),        J(q) = λa.B(a,0̄,a q).

Protect a free letter w. Build safe terms from variables other than w,
application, abstraction with fresh binders and one extra constructor
B(a,t,Y) for safe a,t and **arbitrary** Y. All print programs are
closed apart from their index. Substitution of safe terms for ordinary
variables preserves safety by induction, including in the receiver.
In particular J(q) is safe for any q. Safety here is about a chosen
spelling with a chosen construction.

Run a safe spelling on the unshared machine. Before entering a marked
B on the head spine, all pushed operands and operators are safe after
inlining. Indeed applications split outside the marks and lookups and
pops realize safe substitutions. If a mark is entered, the exterior
stack stays in place forever. With s the successor expression and E
the first print, five pops give the following head calculation for
arbitrary T, without inspecting a,t,Y,T.

    Wₐ t Y T  →*  Wₐ t (a E(t)) (B(a,s(t),Y) T).

Initially T = Rₐ t. The old Y may be exposed during this first
block. At block end it is inside a fresh whole B and the tail is safe.
In each later block all five operands are safe, including the tail.
Each partial operator consists of fₐ and a prefix of those operands,
also safe. After five pops the same assertion applies again. Inlined
terms give exactly these formulas even when a variable lookup follows
many aliases. The machine never enters the tail. This proves two facts.

* No head w can be reached. For any filling of w the run outside marks
  is identical up to filling, and after entry the block schedule is
  independent of the filling. No lookup dispatches w.
* Some finite bound excludes **every** completed push with an unsafe
  component. Only the first entered block can split its own mark.
  Take the maximum completed length there, or zero if none. The bound
  may depend on the spelling. Older exterior pushes still pending at
  entry never pop.

The same assertions about head exposure and long records hold modulo
β. For head exposure use weak-head standardization and confluence.
For records use [survival under conversion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5fbff0e2b44c0969bace4faf0c99d95c00b863cb/notes/long-arguments.md#1-a-configuration-preserved-by-conversion).
For b single steps in either direction and desired bound l on the safe
side, demand length above 4ᵇ max(2,l) on the other side. The push
transfers with length above l and componentwise β equality, including
all older frames. No uniform bound over conversions is needed. Changing
representatives *after* learning the bound would break the game.
Expand any answer U to (Iⁿ (λq.U)) z with q fresh. This supplies a
completed push with bare operand z and arbitrarily long duration.

## Replaying both ways

For the forward implication of (1), write the initial input as

    Hⁿ z =β ⟨Fⁿ(z K), J(Hⁿ⁻¹ z)⟩.

At every turn keep a template P(x,w) safe for w. Relate the H play
to the F play by the respective representatives

    P(z K,z)                  and                  P(x,I).

Initially use the same outer context on ⟨Fⁿ x,J(Hⁿ⁻¹ w)⟩. On the right
this is a closed context on Fⁿ x. The names x,w are distinct. If a
left representative differs by β, transfer its long record to the
displayed left spelling first. No lifting of β equality to independent
variables is assumed.

Given a right bound, ask the left winning strategy for a push long
enough to survive that conversion, exceed the right bound and avoid
the first unsafe block in P. Up to dispatch of x, the template has
exactly the same visits on both fillings. Substitution of z K for x
can only add a permanent push at that dispatch, followed by stopping
at z. There are no further completed pushes. Thus the transferred
push comes from P itself and occurs on the right with the same length.
Its template components are safe. Applying the same chosen program
to them gives the next P, with the left answer correct modulo β.
If the left stops at z with k operands, w was never dispatched, so
the template reached x with k−1 operands and k ≥ 1. This is a right
win. An infinite right play would give an infinite left play.

Conversely project the first field. This gives Fⁿ(z K). Simulate
the F strategy by substituting z K for its free input throughout.
All completed pushes survive unchanged up to the extra permanent
push, and each successful arity increases by one. Representatives
can be chosen before each bound. This proves (1).

## Limits

Iterate the lift m times to exclude every arity below m simultaneously
at all positive depths. In particular the bare-input premise of the
[exponential path test](route-c-trace-width.md#proof) cannot follow
from two distinct fixed points and injectivity. This concerns the
existence of a reading. It does not transfer counts of matching paths.

Even allowing all arities, the [stream example](route-c-stream-cuts.md#the-stream-and-the-list)
has F z = Ω (C(J(z))). Every positive iterate is safe for z. At every
restart the challenger can force another safe representative by the
bound above. That example is injective and has infinitely many fixed
classes. The open question is whether *finite* nontrivial count forces
an unbounded-arity reading or a different way to separate inputs
inside the list.

The controls compare a whole block with two β reducers and check
older arguments, restarts, early leaks, late calls and arity shifts on
finite runs. They use constant prints and do not certify the proof.
