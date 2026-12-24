# Two proofs for every depth

24 December 2026. [Question on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8030105034).
Draft base c86c965. Ordinary arguments for review, with two
separate Lean tests below.

## Question and test

[Call histories](call-histories.md) gives different proofs for
different radii. Can one fixed list have unbounded growth?
An obstruction to such growth at even one required term would
give an infinitude test. First check interchange when marks are
introduced **after** a reduction, especially a duplication.
Then try to embed actions at arbitrary closed terms. If this
works, check whether changing the selected sites can have any
effect on the value.

Use [§2 there](call-histories.md#2-pieces-and-reversible-proofs).
Fix a closed normal Q with Q I reducing to F. For I = λx.x put

    D = λd q a v w b.q I
    P(t) = λx.x D Q t (x x)
    U(t) = P(t) P(t).

Fix a normal closed tag t. Track literal U = U(t) with successor
the last U in the step U → (P(t) D Q t) U. Write V for its beta
class or U as a representative. We have F V = V. Use this same
U for all the piece algebras and groups below.

A piece at X is a selection of U sites at some full development
ΔⁿX, modulo agreement of their descendants at some later stage.
An exterior step copies or erases marks by substitution, a step
at a mark transfers it to the indicated successor. New U's get
no mark. Boolean operations on pieces use a common stage.
There may be no greatest piece. A beta proof (parallel steps and
their inverses) gives an isomorphism by alternating completions.
G(X) is the group of the permutations of pieces induced by
proofs X to X. For a fixed class a of F, filling a piece by a
means replacing its selected U's by a at a representing stage.
This gives a well-defined class, invariant under proof transport,
since the selected step reads F a = a. Disjoint pieces can be
filled simultaneously, with different fixed classes.

## 1. Results

Suppose that

1. F has at least two fixed classes.
2. All U(s) for **closed** s have the same class V.

Finite nonunique count would imply both, by
[the tag argument](nested-guards.md#2-a-source-of-changes-in-each-late-image).
They also hold together in a known
[infinite example](nested-guards.md#7-a-control-with-the-literal-probes).

* Wherever there is **one** nonzero piece at a closed X, G(X)
  contains a subgroup isomorphic to G(W) for **every** closed
  W. In fact it contains their restricted direct sum. This
  applies in particular at every H(Y) with Y having a complete
  backward history under F and H nonconstant on the image of
  every power, by [the two-hole test](call-histories.md#when-the-pieces-exist).
  This includes every fixed Y and every closed H distinguishing
  two fixed points.
* In each such G(X) there are two elements and a single nonzero
  piece whose images by **all positive words**, including the
  empty word, are pairwise disjoint. Thus the same two proofs
  work at all depths. This concerns a free semigroup. The
  [bounded-radius result](call-histories.md#1-conclusions)
  handles inverses too, with generators depending on the bound.
* The construction for arbitrary X permits **all** the images
  in this test to be changed independently at finitely many
  words without changing the closed value. At a special family
  of observations we can instead arrange that changing **any
  one** of them to a different fixed class changes the value.
  Both behaviors occur at the same observed term.

Consequently any obstruction based on excluding a subgroup at X
has to confront the actions available in completely unrelated
closed terms. The conclusions do not count solutions.

## 2. Interchanging histories

Here are details to justify the action even on sites born late in
a computation. A round selects any subset of current redexes
and develops them inside first. Use / for projection by residuals,
writing q/p for what remains of q after p. A square on two rounds
p,q develops exactly their union. In particular

    p ; (q/p)      and      q ; (p/q)

have the same target, transfer every old marking identically
and leave precisely the same residuals of any third selection.

To see this, give the old redexes distinct labels. When firing
one set, preserve labels on unselected redexes under substitution,
give new redexes no label and discard the label at each contraction.
Firing sets L then M gives exactly the decorated result of firing
their union. Induct on the syntax. Firing commutes with substitution
because only labelled constructors contract, including after a
substitution exposing a new unlabelled redex. The contracted case
now follows by this substitution identity. This also handles the
old marks by taking each marked U to be a labelled atom, either
kept or fired once into (P(t) D Q t) U with just the last U
marked and no old redex labels left inside. U is closed with
normal proper subterms, and cannot be a binder before firing.
Erasing the atom convention therefore implements the same rounds.

Project paths by rectangular grids, suppressing empty rounds.
Two adjacent faces of a unit cube give

    (r/p)/(q/p) = (r/q)/(p/q).

This holds as a residual selection, by the third-label assertion.
For paths the same identity follows by filling the rectangular
box of unit cubes in order of increasing coordinate sum. Its
opposite boundary grids compute exactly the two projections.
The two arms of a rectangle give identical mark transfers by
the square assertion.

Here is a precise way to use that calculation. Order finite
paths out of X by p ≤ q if p/q is empty. This is a preorder.
Self-projection is empty. If p ≤ q ≤ r, the cube gives
p/r = (p/q)/(r/q) empty. For p ≤ q use q/p for the transition
of markings from the endpoint of p to that of q. These
transitions compose. Indeed in the square at the endpoint of p
on q/p and r/p, the residual of r/p after q/p is r/q and the
other residual is empty. The preorder is directed. The arms
of any rectangle are mutually ≤ and dominate both inputs.
For example projecting q over p ; (q/p) leaves nothing.
Projecting q ; (p/q) over the same arm then leaves nothing
since the residual of that arm after q is p/q. Use symmetry
for the other direction.

The powers of full development are cofinal. A path of k rounds
projects to the empty path over k full rounds, since the first
full round exhausts the first round and projects the rest to
at most k−1 rounds. Thus using selections at the endpoints of
arbitrary paths, with the indicated transitions, gives exactly
the original pieces. In particular histories mutually ≤ give
the same record for any common marking at their endpoint.

For a path a from X to Y, **prepending** a to the history of
a selection at Y is an isomorphism back to pieces at X. Common
prefixes cancel in projection, so it preserves and reflects
the preorder with its transitions. The paths beginning with
a are cofinal by the rectangle construction. This proves the
isomorphism and shows that its forward inverse takes initial
marks along a. For one round a this is exactly the original
alternating isomorphism. Indeed a followed by its completion
a⁺ = ΔX/a is equivalent in the preorder to ΔX, and likewise
a⁺ followed by a⁺⁺ to ΔY. Such equivalences persist on adding
a common suffix (project the suffix over itself), and on
prepending. Hence a followed by n full rounds on Y is
equivalent to n full rounds on X followed by the 2n-th
successive completion of a, with a the zeroth. Appending
the next completion gives n+1 full rounds on X, as in the
original inverse formula.

In particular the two arms of a residual rectangle induce equal
maps on **all** pieces. And there is a useful context rule.
For an open context C(z), send a piece at W into C(W) by running
its presenting history in all displayed copies of W and using
the same selection in each. The transition for two comparable
histories is the same transition in each copy, so this is a
well-defined Boolean map. It may have a kernel. The map is
natural both for a proof on W and for an open proof on C.
For the former use prepending inside all copies. For the latter
slide a history in W across a step on C. The residuals inside
the surviving copies are exactly that history, while the
outside step is the same open step with the endpoint substituted.
This is the rectangle just proved, even for erased or duplicated
holes. Steps in reverse follow by invertibility. The same proof
applies to several distinguished holes.

## 3. Every group fits inside a single tag

First let C(z) be any context closed except for z such that
every reduct contains z. Write Ω = (λx.x x)(λx.x x). At
C(Ω W), a loop in a closed W can be run in all the displayed
copies simultaneously. This gives an embedding

    G(W) ↪ G(C(Ω W)).

Indeed Δⁿ of the whole term is exactly (ΔⁿC)(Ω (ΔⁿW)).
The guard never supplies a binder, and ΔΩ = Ω. No U straddles
a guard. There is none in Ω, the application Ω L is not U,
and a larger such U would contain a proper redex. Consequently
a nonzero piece in W gives a nonzero piece by the diagonal map
of §2. There is a copy at every stage and no inner selection
ever disappears in all the copies. Naturality proves faithfulness
provided the map factors through G(W).

For the factorization, consider a selection at the displayed
stage n. First project the loop across the exterior history
C to ΔⁿC. It now runs in each remaining copy. At this
presentation the exterior selections are fixed and each
individual interior part can be treated separately, with the
other copies left unselected. The interior selection at ΔⁿW
is just a piece presented using the first n full rounds on W.
By §2 the action on that part is the same context map applied
to the image of this piece under the original loop at W.
One may distinguish all copies by separate variables here.
A loop acting trivially on pieces of W therefore acts trivially
on the entire algebra, including every selection born late.
This proves the assertion. The argument works with finitely
many separately guarded slots. Actions on disjoint slots
commute by the rectangle rule.

Now take any nonzero piece of X. At a representing stage
select its U's and replace them by U(z) for a fresh z, giving
C(z). Every reduct of C(z) contains z. Otherwise project the
reduction by substituting the original t. Each marked U(z)
keeps z in its successor, so losing z would erase all the
selected marks, impossible. By hypothesis 2, C(s) = X for
**all** closed s. Apply the embedding with s = Ω W and
transport back to X along one proof. On the diagonal copy of
the piece algebra of W, every simultaneous finite filling by
fixed classes is invisible. Indeed it can be done inside a
single new closed W, giving another closed tag. This argument
only uses simultaneous changes in all copies, with the same
change in each.

For the direct sum take a closed generator of the stream with
unfoldings

    Lᵢ = Ω Wᵢ Lᵢ₊₁,

where the Wᵢ enumerate the closed terms. For example take a
syntax enumerator E on numerals and apply a fixed-point
combinator to λh n.Ω (E n) (h (succ n)), then supply the
ith numeral. Use only a finite number of unfoldings at a time
and fix one proof of each. Each displayed Wᵢ is protected
and persists separately, by the guard calculation. Inserting a
loop at that slot and conjugating back agrees at every longer
prefix, since further tail unfoldings commute with it. For
each finite prefix the product acts faithfully by restriction
to the individual slots. This gives the restricted direct sum
in G(L₀), hence in G(X).

## 4. A single pair of proofs

Here we only need hypothesis 1. We construct W with the
required action. Write

    d = λd u a b.d d u b a
    Z(x,y) = d d (Ω U) (Ω x) (Ω y)
    r = λr.Z(r r,r r)
    T = r r
    f = λx.Z(x,T)
    j = λj x.j j (f x)
    M(x) = j j x
    W = M(T).

The following are literal forward computations.

    T → Z(T,T)
    Z(x,y) →⁴ Z(y,x)
    M(x) →² M(f x) → M(Z(x,T)).

The two paths from W first take the third computation at T.
One stops there and the other takes the swap. Close each by
the inverse of the first step inside M, giving loops g₀,g₁.
The whole incoming argument goes to the first, respectively
second, branch before closing.

Index vertices by binary words, with the empty word ε at
the root. To present a piece A_w expand the displayed T in
M, then follow w inside the Ω guards, expanding the T reached
at each step. Select just the U in the vertex operand Ω U at
the final vertex. Any finite list can be presented together by
expanding a sufficiently large finite tree. Additional expansions
are in separate branches or below vertex operands, so the
selected sites are unchanged. Distinct vertices, even comparable
ones, give disjoint pieces.

A_ε is nonzero. The initial mark at U is nonzero by filling
with two distinct fixed points. In d d u a b with distinct free
variables the only steps run through the four head contractions
and repeat with permuted arguments. All three variables persist
and every reduct is an application. Substitution of terms headed
by Ω creates no exterior steps. Thus Z(x,y) has no abstraction
reduct, needs x,y and retains the guarded vertex operand.
Also M(z) needs z. By
[the head calculation](invariant-projections.md#orbit-codes-at-an-actual-join)
every reduct has an argument reducing from fⁱ z. Each such
iterate needs z since it is convertible to the corresponding
nest of Z, using confluence and the guards. Substituting
Z(T,T) for z in M(z) creates no boundary step, so at least one
copy persists with a descendant of the selected U.

By the context rule in §2 the open calculation M(x) to
M(Z(x,T)), with or without the swap, carries the piece presented
inside x to the same piece inside the indicated branch. Pulling
back by the closing step is precisely using one more initial
expansion in the definition of the address. Hence

    gᵢ A_w = A_{iw}.

This proves both nonvanishing and the free positive action.
Putting W inside §3 gives the asserted invisible version.

## 5. Seeing the changes

Use both hypotheses now. From the collision of two normal tags
take B and p > 0 satisfying

    B(x,V) = Fᵖ x = B(V,x)                                               (1)

at a free x, as in [the two-tag calculation](nested-guards.md#2-a-source-of-changes-in-each-late-image).
Take any closed observer H with H(Fᵖ x) = H(x) openly.
There is one separating **all** fixed classes, namely

    H(x) = j j x,      j = λj x.j j (f x),      f = λx.Fᵖ x.

Indeed H(a) = H(b) gives a common reduct whose operand is a
reduct of both fⁱ a and fᵏ b by the same head calculation.
When a,b are fixed this gives a = b.

At H(V) use a fixed proof e of V = B(V,V), inside H.
Use the following two open proofs at x = V, then close each
by the inverse of that same lifted e.

    H(x) = H(B(x,V)),          H(x) = H(B(V,x)).

Call the resulting loops h₀,h₁. Form pieces L_w by expanding V
according to the address w using e at the current leaf. At the
end mark the whole U at that leaf. In particular L_ε uses no
expansion. This uses arbitrary beta proofs, with the final
selection transported back by the inverse, and works whether
or not e is forward. As before the context rule gives

    hᵢ L_w = L_{iw}.

Incomparable addresses give disjoint pieces by expansion of
both branches. Filling any one L_w by a fixed a gives exactly
H(a), by (1) on the path back to the root. When H separates
V from a, each of these pieces is therefore nonzero. Use
h₀h₀ and h₀h₁ (rightmost acts first) on L₁. The addresses
obtained are all strings of blocks 00 or 01 ending in a
single 1. No two are comparable, even including the initial
address 1. This proves the visible version with one pair of
proofs. In particular §3 and §4 apply also at this very H(V).

## 6. Tests and boundary

With Lean 4.33.1 from formal/ at the base revision, using
`lake env lean --stdin` and temporary inputs outside Git:

* FullCube.lean, SHA-256
  `e95c255ed859931d60e24e626d5b46f112d9ae7ad8d67f5dd0b0f99f7341c856`.
  CubeTests.unionSteps checks the two successive firings on
  labelled beta syntax including capture-avoiding substitution.
* OrbitTree.lean, SHA-256
  `c293f4d5cb2730c47f2cc34892656c26fe2e30ec51b7a59ce51dff80c08b4b76`.
  OrbitTree.swap, unfold and go check the four, one and two
  weak head steps in §4 with arbitrary constructor parameter
  u in place of U. The last contraction of f x is inside the
  operand, separately by definition.

Both passed, reporting propext and Quot.sound. The extra atom
rule, passage to pieces, group embeddings, readings and global
consequences are ordinary arguments. The gap is still a
statement about **all** solutions. Even §5 identifies the
readings at different words when changing one site. It does
not supply distinct fixed classes or even put the joint reading
of two sites in the fixed set. Can one force relations on
joint readings by choosing an observer with additional equations
instead of just H(Fᵖ x) = H(x)?
