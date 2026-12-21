# Finite fixed-point tests can all pass without a uniform return

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7917617847) · [Problem](../research/problem.md) · [Finite controls](../experiments/route-c/settlement.py)

**Ordinary argument in λβ.** There is a closed G and an infinite set A
of closed G-fixed classes with the following properties.

* A computable sequence of closed maps Pₙ eventually agrees at each
  closed input with an external idempotent map onto A. Two distinct
  a,b in A are fixed by every Pₙ.
* No closed H fixes a,b and takes every closed input to a G-fixed
  point, even allowing answers outside A. This remains impossible
  if each output may first take its own finite number of G steps.

Thus even one common program per finite batch, with eventually stable
answers, cannot in general be made uniform. G itself has infinitely
many fixed classes. This does not decide the finite-count case or
assert that the iterates of G settle everywhere.

**Why this matters for the count.** For any operator with distinct
fixed a,b, even a separate program H per single input x, fixing a,b
and making H x eventually fixed, would imply infinitely many solutions.
Indeed given a proposed finite exhaustive list, build a self-referential
x searching for H, m and proofs of the two pins and Gᵐ(H x) equal to
a listed value. Return b for a and a for every other listed value.
Any success contradicts the pins and fixedness, while pointwise
existence and exhaustion force success. The example below rules out
requiring uniformity as a way to capture this pointwise criterion.

The choice of pins matters. The same diagonal works for any partial
computable β-invariant classifier defined on all fixed terms and
distinguishing a from b. Search for a fixedness proof and classifier
answer instead of list membership, switching away from that answer.
Thus the [isolated answer example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/universal-dec20.md#841-one-periodic-state)
also obstructs the pointwise condition for some pairs at infinite count.

## A list with finite tables

Write = for β, ⟨u,v⟩ for λs.s u v and use nested pairs with normal
numerals for tags and indices. List all closed texts tᵢ effectively
with t₀ = Ω = (λx.x x)(λx.x x) and t₁ = I = λx.x. Use the
[normal list L](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/finite-without-return.md#2-normal-generators)
with the [sparse dispatcher](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/fixed-endpoint.md#3-charging-a-match-between-different-colours).
Write J(M) = Ω (L(M)), using the literal abstraction for L(M).
Define closed operations by abstraction over the indicated input.

    F x = J(⟨0,x⟩)       Xᵢ = J(⟨1,i⟩)       Bₙ x = J(⟨2,n,x⟩).

Print the following links and use a reflexive tag 3 filler elsewhere.

    ⟨1,i⟩ — ⟨0,Xᵢ⟩              for every i
    ⟨1,i⟩ — ⟨2,n,tᵢ⟩            for every i ≤ n.

Use a distinct address for each request. In the cited dispatcher the printed
packet is recovered by **forward reduction to its literal syntax**.
Given a numerical enumerator index, compile the generators first,
compute the Xᵢ texts from them and place each request at an address k
with k+2−b ≥ 1 for both ends of each request. Here b is the computed cost from the
first binder to the packet, independent of address padding. Use the
numerical recursion theorem on this text-producing algorithm. Queries
compute syntax without running the displayed terms. No tests for
inequality of inputs occur.

Write δ = λx.x x. In (δ δ) U the outer application has an application
as operator. Its left child contracts only to itself. By induction
every reduct is Ω U′ with U →* U′. Thus the result is a zero, and
any join of two such terms projects to a join of the arguments.
Consequently J has the same kernel as L.
In particular F Xᵢ = Xᵢ and Bₙ tᵢ = Xᵢ for n ≥ i. Equal inputs give
equal names by taking a common n.

**Separation.** If the converse fails, minimize the sum of the two
parallel round counts to a common reduct of Xᵢ and Xⱼ with tᵢ ≠ tⱼ.
Strip Ω. Colour each request and its two ends by the β-class of tᵢ,
using a separate filler colour. Give old data packets their respective
colours. By [joint projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions)
the two readings of the join add equally many tokens from each level.
Thus some matched tokens have different colours. The same raw print
cannot supply both. By [the packet estimate (2)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/fixed-endpoint.md#forcing-both-charged-prefixes)
the decoded packets join within the old sum less at least one per
printed token. Different tags cannot match. Tag 1 forces equal indices,
tag 2 forces equal inputs and tag 3 has only one colour. Thus both
tokens are tag 0 prints. Projecting their second fields gives a
strictly cheaper counterexample. This proves separation without
assuming that the links already have faithful colours.

By the [list kernel](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/finite-without-return.md#reading-a-finished-forest)
each component now has at most one tag 0 vertex modulo β. Indeed a
table collision identifies equal input classes, whose names agree,
and a name collision identifies equal input classes by separation.
So F is injective. For a fixed n, if Bₙ x is an F output, its table
packet must meet a listed end. Thus it is one of X₀,…,Xₙ.

## A zero input forces constancy

A zero has no abstraction reduct. Suppose Y takes every closed input
to an F-fixed point and Y(c) = Xᵢ at some closed zero c. We prove
Y constant on closed inputs. The argument adapts the
[finite tree](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/cycle-certificates.md#2-a-finite-tree-at-a-given-price)
and [finite cover](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/closed-images.md#2-selecting-a-predecessor)
to infinitely many names.

Join Y(c) to Xᵢ and continue to a finite tree from Xᵢ. A label in
this tree is Ω applied to a finished list under its binder. Each
payload is a data packet, a filler, a table packet with literal n
and possibly reduced input, or a tag 0 packet containing a child
label. To obtain such a tree, perform one complete front and back
expansion at each old stage and terminal respectively, normalizing
indices. Decode every newborn print immediately to its literal packet,
leaving new child labels untouched until the next wave. Also advance
old child labels recursively and fully develop old table inputs.
This extends a full parallel development since the generators are
normal, old payloads move intact and Ω develops to itself. Hence as
many waves as rounds on the Xᵢ arm suffice by cofinality. This is
the length of a chosen forward path to a common reduct. Conversion
alone does not give a path of length zero on that arm.

Mark the supplied c on the Y path. Copies can reduce, disappear or
duplicate, but cannot supply binders. Replacing the surviving copies
by z therefore replays the path from Y(z), omitting internal steps.
The marks are disjoint closed zeros. In a label outside its payloads
they can cover only the entire label or its Ω head. The recursive
spines contain the local binder variable, the list itself is an
abstraction and closed subterms of normal syntax are abstractions.
Inside packets the normal tags and row numbers stay intact. The
pair spines have bound heads. Thus marks inside a packet can only
affect a table input or a child label. In particular we finish
decoding before we change any marks. No pending decoder has to
remain correct under an arbitrary change of input.

Assume Y varies. Start at the root and maintain that the marked
subtree with z filled by x equals Y(x) for every closed x. A mark
covering the whole label or its Ω head gives x or x applied to one
operand. At x = λu.I these have abstraction reducts, impossible for
an F output. Otherwise strip Ω and use the
[forest score](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/finite-without-return.md#reading-a-finished-forest)
on the remaining list at each x. It equals L(⟨0,Y(x)⟩) since Y(x)
is fixed. Give weight one to the component of ⟨0,Y(x)⟩ and zero
elsewhere. The sum over existing payloads equals one plus a sum of
nonnegative level weights. Some existing payload therefore supplies
that component.

A data packet gives a single possible Y value, a table row gives
only finitely many and a filler gives none. A tag 0 child V gives
F(V(x)) = Y(x), hence V(x) = Y(x) by injectivity and fixedness.
All these tests are finitely many β-invariant, computably enumerable
predicates on closed x. One holds everywhere. Otherwise choose a miss
for each and use a self-referential closed term returning the miss
of the first test verified on its own text. The cover forces a return,
contradicting invariance. This uses only finite constants and the
numerical recursion theorem. Variation excludes all constant tests.
Descend to the successful child in the **same finite tree**. This
strict descent proves constancy.

## Pinning the very same fixed points

Let π₁,π₂ be the Church projections. Put

    G w = ⟨π₁ w, F(π₂ w)⟩,       Pₙ w = ⟨π₁ w, Bₙ(π₁ w)⟩,
    Aᵢ = ⟨tᵢ,Xᵢ⟩,               a = A₀,   b = A₁.

Start the sequence at n = 1. Every G solution is a pair whose second
field is F-fixed, and conversely. Every π₁ w occurs in the enumeration,
so the eventual answer Aᵢ for π₁ w = tᵢ is well defined and fixes
each Aᵢ. Taking a maximum works on every finite sample.

If H were uniform, write D(u,v) = π₂(H ⟨u,v⟩). Every D value d
satisfies Fᵐ⁺¹ d = Fᵐ d for some m ≥ 0, since π₂(G w) = F(π₂ w).
Injectivity cancels all m steps. Thus all D values are F-fixed.
Since D(Ω,X₀) = X₀, constancy in the first input gives D(I,X₀) = X₀.
Since X₀ itself is a zero, constancy in the second gives D(I,X₁) = X₀,
contrary to H b = b and separation.

**Controls.** Two β reducers check the wrapper on sample arguments.
The script checks packet graphs for all partitions
through five indices, including spurious self-consistent mergers if
the strict price argument is omitted. Removing the row index gives
one table for every input and defeats the finite test. The script
also checks finite score and pair examples. It does not check the
λβ projections or the recursion theorem.
