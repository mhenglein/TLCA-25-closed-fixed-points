# A common centre can absorb every open presentation

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7920228177) · [Problem](../research/problem.md) · [Finite controls](../experiments/route-c/stream_cuts.py)

There is a closed β-injection F with all three properties below.

* Every sequence of [common cuts](route-c-common-cuts.md#preparing-the-sequence)
  gives just one answer U, even varying all open joins, tags and normal
  decoders as specified below. Thus U passes (1) there for **every** menu.
* For every k ≥ 1 an open presentation Kₖ of F is injective on closed
  k-tuples. No fixed finite number of input slots covers these presentations
  by wiring each slot to an input, even at depth one.
* Curry's point and a closed injection of the entire closed quotient for
  each positive arity are fixed, disjoint from U and from each other.

So even unbounded independent branching does not force the sequence to
escape when two answers exist. The example itself has countably many.
This is an informal argument in finite pure λβ, extending the unary
[normal decoder example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/normal-programs.md).
The new issues are independent copies at a restart and at a final comparison.

## The stream and the list

Use [A123 normal generators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/finite-without-return.md#2-normal-generators).
Write L(x) for their initial forest J(x). Recall that L equates the two
prints at each address. If every pair of prints already agrees modulo β,
the [kernel calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/finite-without-return.md#reading-a-finished-forest)
makes L injective on closed classes. Take I = λx.x, Ω = (λx.x x)(λx.x x) and

    ⟨x,y⟩ = λp.p x y,     D = λr t p.p t (r r t),     C(t) = D D t,
    B[z] = Ω (C(L(z))),   F = λz.B[z].

C(t) opens in two steps to ⟨t,C(t)⟩. Equality of Ω applications implies
equality of their arguments by confluence since Ω only steps to itself.
This is cancellation in a proof. No program to remove Ω is assumed.

Choose r ≥ 1 and closed normal W,E with W z … z E = F z openly at fresh z,
using r copies. For closed vectors a,b of length r and one closed c put

    V(a) = λv p f.f (v v a₁ W E) … (v v aᵣ W E),
    A(a,b,c) = V(a) V(b) c W E.

A reduces to W A(b,b,a₁) … A(b,b,aᵣ) E. The result ignores c. Hence
A(b,b,c) is fixed by the open equation, and A(a,b,c) equals it. The
tags can be arbitrary, independently in each position. This includes
every common-cut seed, taking all tags equal.

As default use r = 1, W = λs q.q I s and E = λi.F°(i) with each application
P Q replaced recursively by i P° Q° for fresh i. Then E I →* F. Let U
be this A with identity tags. At address k print U in front. At the back
try a finite instance as above with paths

    W z … z E →* J(z) ←* B[z].

Require h < k where h counts single steps from B[z]. Print the literal A
on success and U otherwise. Repeat each trial at unbounded addresses.
The default has h = 0. Use the same [forward printer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/normal-programs.md#1-which-systems-are-printed)
as in the unary case. By numerical self-reference the program has its
index, writes both normal generators with the numeral parameter s guarding
applications by s I I, then writes L, F and U literally. Checking finite
paths uses only that syntax. Decoding the computed bracket abstraction
data gives a forward reduction to the requested print without running it.

Thus L(U) = L(A), giving F U = F A. Both are fixed, so A = U for **all**
instances. Now the kernel gives injective L, hence injective F by Ω
cancellation and first projection. For Kₖ replace C(L(z)) in B by the
stream with first k−1 entries L(x₁),…,L(xₖ₋₁) and tail C(L(xₖ)).
The diagonal is F z openly. Cancelling Ω and projecting any entry proves
the tuple assertion. Wiring fewer than k slots would miss some input.

## Continuing arbitrary reductions

A layer is Ω applied to a finite prefix of pairs ending in D D ℓ, including
an empty prefix. Each entry, including ℓ, is a finished expansion of L
with one old input and a finite number of prints. Keep its expansion
history. A clean tower is a leaf A or a layer with clean towers at all
old inputs and prints. All such towers equal U. Indeed fold the forest
expansions backwards using equality of the prints to U. Every entry
then gives L(U), so the layer gives F U. This still works after independent
closed changes to any leaf tags. We can also leave the old inputs of one
outer layer free. Identifying them as z gives B[z] modulo β.

Write Δ for full development of all pre-existing redexes inside out.
Give a leaf rank k if it has a certificate with h < k, allowing also
rank zero for the default decoder with any tags. Prints at level k can
be restored literally at rank ≤ k.

**Claim.** Δ of a rank k leaf reduces to a clean tower whose forest levels
and ranks are ≤ k. Induct on k. Since W,E are normal and no tag is an
operator, Δ followed by the remaining activation steps yields

    W T₁ … Tᵣ E,       Tⱼ = A(Δb,Δb,Δaⱼ).

All Tⱼ still have rank k. They need not be identical. First work on B[z]
with z free. Make h waves as in the
[unary induction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/normal-programs.md#2-why-partially-evaluated-prints-cause-no-regress).
Each wave completes every old forest generator block, normalizes indices,
restores new prints literally and advances old leaves by the claim.
It advances the old entries first and opens the last D D ℓ in two steps,
copying its advanced entry. Ω stutters. This extends Δ since the only
additional exterior redexes are D D and the redex of Ω. Pair binders
are fresh and never applied. Old forest inputs move once per block
under their protecting variable. After j waves local levels and ranks
are ≤ j since each block adds at most one level and prints at the old
level. Thus only lower ranks were used, with no waves for rank zero.

By the [parallel triangle](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/finite-without-return.md#cofinal-finite-forests),
J(z) reduces to this endpoint. Indeed any h-step target reduces to Δ
iterated h times, which reduces to the h-wave result by monotonicity.
Replay the whole path from W z … z E through J(z) to this endpoint
with the r inputs renamed distinctly. Renaming free occurrences cannot
remove a contraction. Transport each name with its copies along this
particular path. The endpoint has one old z per entry and no others.
Substitute Tⱼ for name j. The result is a clean tower with the claimed
bounds, proving the induction. Now waves can be iterated freely. The
same triangle shows every reduct of U can continue to a clean tower.

## Solutions the list misses

For m ≥ 0 let t be m arbitrary closed operands and write vectors as
successive arguments. Put

    Wₘ(t) = λd r₁ … rₘ.F (d d t),       Xₘ(t) = Wₘ(t) Wₘ(t) Iᵐ.

The last m arguments are ignored. Opening once therefore gives
Xₘ(t) = F Xₘ(t). For m = 0 this is Curry's point.

We need a stronger exclusion than for a single recursive slot. Allow
two different halves of the same arity m, each of form

    λd r₁ … rₘ.H[ d d tⱼ ]ⱼ,           H[z,…,z] = F z openly.

The only free positions of the body template H are its separate holes.
Use fresh binders and a possibly different closed vector tⱼ of length m
at each hole. Apply one half to the other and then to any m closed
arguments. **No such call equals U**, even without a proof of fixedness.

Indeed, in internal reductions each block d d tⱼ is neutral. It can only
reduce in its tags or travel as a whole, including copies and erasure.
Every other contraction projects to one with z for the blocks. Hence
the open equation persists. Some block remains by nonconstancy. No such
body can reach an abstraction or variable head. Either would project
to the same kind of head, including head z for an exposed block, contrary
to the rigid Ω in B[z] by confluence. Thus the halves have exactly m+1
leading binders and lack head normal form.

Mark just the application of the two halves, starting at generation zero.
At its contraction, in each surviving block of the first half mark the
second half applied to itself one generation later. Exterior steps
transport, copy or erase marks. They remain closed and disjoint. On
any finite path choose p larger than all generations encountered.
Replace surviving marks at generation g by

    λr₁ … rₘ.F^(p−g) v

for arbitrary closed v, omitting the prefix at arity zero. The result
equals Fᵖ v. Indeed at a marked step the next readings ignore their m
arguments, so the open equation for H gives the previous reading.
Interior steps do not affect a reading and exterior steps commute with
the replacement by closed terms.

If the call equalled U, continue a join to a clean tower from U, still
tracking marks on the call side. Outside leaf tags every redex operator
in that tower has head normal form. They are the normal generators,
D, λx.x x or V(a) with head f after its binders. No tag is an operator.
Thus every surviving mark is in a tag. All readings leave the tower
equal to U, making Fᵖ constant, impossible.

## Comparing two escaping calls

Suppose Xₘ(t) = Xₙ(u). On the right install B in both halves before
taking a join. Use stops built out of layers as above, with clean towers
at prints and a smaller such stop at **each** old input. Terminate with
two identical halves applied to one another and then to n closed arguments.
Each terminal half has one layer as body with clean towers at prints
and d d u′ at every old input, with u′ componentwise reducts of u that
can vary from slot to slot.

These stops are cofinal. In a wave develop the two identical terminal
halves identically. Complete their bodies by the same layer wave, also
developing the tags. Δ already contracts their application. In its
result perform the first body's completion by substitution with the
developed second half for d. Finish each copy of that second half by
the same completion. Remove the n dummy binders with their arguments.
Every old slot now has a new pair of identical completed halves with
the updated vector as arguments. The new pairs did not need contracting
in Δ. Together with the ordinary layer waves this extends Δ at every
stop, proving cofinality.

Continue the join to such a stop while tracking marks from Xₘ(t). If
a mark coincides with a terminal pair, counting binders gives m = n.
In a matching half choose any block headed by d d. All occurrences of
this d are in such blocks on both sides, so the next m operands give
common reducts of the corresponding tags.

Otherwise all marks are inside leaf tags, terminal tags or final arguments,
by the same redex inspection. Read with v = U. The left gives U. On the
right all print towers still give U. The changed terminal halves still
satisfy the open diagonal by folding each layer with z in every old
slot. The halves may now differ and the tag vectors need not agree
across copies. The stronger exclusion therefore applies to **each**
terminal. But a layer equal to U = F U forces every old input to equal
U by cancelling Ω, projecting its entry, folding and using injectivity
of L. Descending to any terminal contradicts the exclusion.

Run `python3 -B experiments/route-c/stream_cuts.py`. Each reducer checks
382 projections after cancellation, restarts at arities 1–4 and two-slot
mixed openings at arities 0–4. These use small stand-ins for the labels
and decoder. They do not verify the printer or the unbounded argument.
The remaining question is how to use **finite exhaustion** to force a
new answer when a single point passes every open presentation test.
