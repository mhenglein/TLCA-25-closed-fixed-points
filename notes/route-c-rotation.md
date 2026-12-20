# Rotating seeds cannot share a finite fixed set

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7893921645) · [Problem](../research/problem.md) · Ordinary proof sketch in λβ

The [rotating control](route-c-readers.md#attaining-the-entire-region)
passes the branch test and realizes all allowed reader weights.
Nevertheless **no closed H with finite fixed count can fix two
different seeds Xₛ and Xₜ**. H need not rotate, admit readers
or even be injective. We give a restriction on an entire open power
of H. The last section also treats chains with different operators.

## Displays

Fix m ≥ 2. Use D, K, J, Q, V, P and Xₜ as
[defined here](route-c-readers.md#checking-the-control-against-all-solutions).
Allow any closed normal Q in place of the given code, fixed throughout.
Take finite trees

    E ::= z | V | Xₜ | P([u;E₁,…,Eₘ]).

Here z ranges over free names, t over closed normal tags up to α,
and u is arbitrary, possibly open. The tuple binder is always fresh.
Count occurrences of each tag leaf and each name leaf separately.
Ignore V and everything in decorations u. In particular a tag
sitting there contributes nothing.

**Convertible displays have equal counts.** Use the cofinal rounds
of the reader example, leaving name leaves alone and taking Q I as
the new decoration. These rounds preserve counts. At a common
reduct advance to a finished display on one side. It suffices to
check any reduction between displays, by induction on the target.

Factor the head steps before internal reductions, allowing work
under every pending lambda. A variable can only match itself.
At five operands only the literal tagged start is possible, with
unchanged normal tag. At three a literal V could also face a
partly opened tagged seed, but the middle operand would be J
instead of D. These are distinct normal terms.

For a target D D tuple, the two-operand stop of a tagged opening
still has J as its first operand instead of D. The corresponding
stop of V has head λf q.f f [q I;…], whose last body operand stays
a lambda, whereas D ends in q K after renaming. This works even
when the target tuple is normal. After opening, stops with one
operand have a lambda operator. At two operands the state is a
tuple iteratively applied to K. To reach a tuple binder each
application first exposes the preceding tuple then passes all
its fields to K. Head factorization inductively gives the original
children rotated, with only reductions inside them. The decoration
stays first. A seed's first opening already preserves counts.
Apply induction to the child targets and sum. This proves the claim.

## An open restriction from one closed observation

Let H have finite fixed count. A complete history means H Aᵢ₊₁ = Aᵢ
on closed β-classes. Suppose A₀ has no lambda reduct (a zero).
Let C be a closed observer such that C A₀ equals a closed display E.
Then **for some n, C(Hⁿ z) reduces to a display with E's counts,
where z occurs only inside decorations**. Thus the same display,
varying only decorations, represents C B₀ for every complete history B.

All Aᵢ are zeros by the [contextual lambda test](route-c-branches.md#proof-of-the-list-requirement)
applied to shifted histories. Indeed compare A₀,Aᵢ as starts of
(Aⱼ) and (Aᵢ₊ⱼ) for the same finite-count H under the identity
observer. A lambda at Aᵢ would give one at A₀.

At finite count use the [bare calls](route-c-readers.md#what-a-finite-count-would-force)
for H with two distinct normal tags. Use a **separate** normal
decoder Q_H with Q_H I = H, independent of the display code Q.
These calls have one fixed value b.
Cutting their join at one common depth d ≥ 1 gives W with

    W(z,b) = Hᵈ z = W(b,z)  openly.

Use b represented by a bare call on each of the two paths from
C(W(A_d,b)) and C(W(b,A_d)) to a common finished display of E.
Such paths exist by confluence and cofinality. Mark just this
b input and its successors. Initially the mark is a redex Uᵣ
with two identical normal one-binder halves Pᵣ. There is no step
strictly inside it. Its root step gives Pᵣ L Q_H r Uᵣ. Mark only
that last Uᵣ at the next generation. Every exterior step preserves,
copies or drops whole marks by substitution, since a closed redex
is neither a binder nor a free variable. This induction permits
arbitrary wrapping, erasure and duplication by H. In a finished display
the only redexes outside decorations are D D, J J and Jₜ Jₜ.
Their halves have at least two leading binders. So every mark
lies inside a decoration, even when that decoration is arbitrary.

Cut the marked calls on both paths at the same k above all used
generations, replacing generation g by H^(k−g) applied to a fresh
variable. Put a = A_{d+k} and

    T(x,y) = C(W(Hᵏ x,Hᵏ y)).

Then T(x,a) and T(a,y) respectively equal displays with the free
input confined to decorations. Use confluence and cofinal rounds
to obtain actual reductions to such displays.

Lift the first reduction from T(x,a) to T(x,y). Mark copies of a,
skip internal steps, and replay the others, since a closed zero
cannot supply a binder. Replace surviving copies by y. Outside
decorations any such copy must be a **whole display subtree**.
Indeed a closed normal term reaches a lambda. The proper applied
prefixes of the three generators D D, J J D Q and Jₜ Jₜ D Q J t
that precede their full calls reach a lambda too (including D D
before the state). Tuple body prefixes have the bound head k
free locally. This exhausts the other positions.

Hence T(x,y) reduces to a display with no x leaf. The opposite
lift gives a display with no y leaf. By count invariance the
first has neither. Fill (x,y) by (a,b). Substitution changes only
decorations, and

    T(a,b) = C(W(A_d,b)) = C(Hᵈ A_d) = C A₀,

since Hᵏ b = b. Hence the tag counts are E's. With only y filled
by b, T(x,b) = C(H^(d+k) x). Confluence and cofinality give the
asserted reduction with n = d+k. The history
conclusion follows by substituting Bₙ for z.

In particular, take C to be the identity and A₀ = Xₛ fixed.
It is a zero by the head description. Every fixed point of H
must then have a display with exactly one s leaf and no other tag.
This excludes Xₜ for t ≠ s. The same argument propagates counts
along arbitrary finite chains of contextual history equations
when the source histories are zeros at each step. Displays of the
same count can still differ in β.

## Removing the zero assumption for the original seeds

For the specific U = Ω (L M) (L M) of the reader example, even
a chain of contextual identifications of arbitrary complete histories
of finite-count operators cannot relate Xₛ to Xₜ. Here is a short
independent check. In the [visible list argument](route-c-visible.md)
ignore **all** operands on every literal Ω spine, preserving its
arity. The same proof works with these changes.

* Equal masks are preserved by substitution and matching steps.
  Ω only stutters and contains no ignored operand. A newly extended
  spine simply ignores another argument on both sides.
* In the two-substitution proof a changed Ω head still reduces
  to an x spine with all its extra operands attached. An intact
  head protects every operand. The persistence argument now boxes
  whole Ω spines of any positive arity. Applying one extends it.
  The tagged marks there have no such spine above their list
  internally. Thus the permanent visible list conclusion, including
  its finite-chain version for normal menus, holds unchanged.

Every cofinal finished display of Xₛ (finish new Q I to U here)
misses a sufficiently long normal binder chain outside those masks.
Indeed only a fixed finite set of normal pieces is used there,
and a tuple binder immediately has an application body. Thus any
identified term must agree up to these masks after reduction.
Advance such an agreement to a finished display of Xₛ by matching
steps. The other term is now literally a display with the same
active fields, since Ω occurs only in decorations. Count invariance
excludes Xₜ. This last argument alone would fail for general Q.

[Checks](../experiments/route-c/rotation.py) exercise open rotations,
pending binders, closed copy positions and bounded interleavings.
They include erasure inside a decoration. The main gap is still
arbitrary root-active fixed classes without a display invariant.
Even here the argument allows differences confined to decorations.
