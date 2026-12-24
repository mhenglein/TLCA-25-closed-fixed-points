# An infinite tree of reads in one walk

24 December 2026. Base 70e8c65074edd58854dd76dc8d14f7890d0c3742.
[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8043789381) and
[external Lean test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8043881374).
Ordinary argument in finite untyped lambda calculus.

## What this rules out

[Long chains](binding-suppliers.md) could in principle come from
separate finite computations of increasing depth. We show that
the graph supplying these chains must itself contain infinite
paths. Here is the stronger obstruction to
[escaping a cover](binding-order.md#2-one-walk-with-no-fixed-bundles).

Use only **reads** as edges. There is an edge a → b at x if x is
a lookup of a strictly between the push and pop of b. Thus the
pop of a is strictly earlier than the pop of b. We get a
subdivision of the tree of **all finite sequences of natural
numbers** in this graph. Each child edge is replaced by a
nonempty finite directed path. Different paths share vertices
only at their prescribed common endpoints.

* Each branching vertex uses distinct arbitrarily late lookups
  to start the paths to its children. The branching vertices
  all carry the same sufficiently late targets, in the sense
  of finite subsets, using later and later lookups. The targets
  here can be pushes, not necessarily the original stops.
* There can also be infinitely many separate paths at every
  branching vertex leading back to the original family B carrying
  the stops. The paths to B need not end at branching vertices.
* For every m the **same comparison** must carry a whole such
  tree, including these extra paths, in 2m+1 vertex-disjoint
  translates. All corresponding reads, their owners and their
  recipients must match. In particular these are infinite
  translates, not trees of any preassigned finite height.
  The root may depend on m.

An impossibility proof for this last configuration would give
the [power cover](cover-test.md#4-testing-the-free-label) in the
case of a collapsing inert label. Counting after a cover remains a
separate problem. We do not prove the impossibility here.

## 1. One walk and two targets

We first need only a walk on a finite term with infinitely many
finite segments and empty stack between them, as in
[binding order](binding-order.md#2-one-walk-with-no-fixed-bundles).
Assume infinitely many ordinary pushes. An inspection ends a
segment instead of making a push. Each ordinary push has a
matching pop. Use the actual allocations, not variable names.

Mark the node visited at a target, before doing anything there.
Write S(x,t) if the [selected transfer](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences)
for that mark uses lookup x. There is at most one such lookup per
owner. In particular t can be the application at an ordinary push
f, which we also denote by f. The mark is on that node, not on
some node subsequently taken from inside its argument.

Write x ↝ d if there is a positive read path from the owner of x
to d with **that first lookup x**. The first recipient has to be
pending at x. Subsequent edges use arbitrary actual reads.

**Switch.** Suppose S(x,f), and f carries a later target t with
selected lookup u. If S(x,t) fails, there is a binding d pushed before
f, with

    x ↝ d,     S(w,t) for a lookup w of d,     w > u.

Here is the finite version of the
[alternating argument](binding-order.md#4-compare-a-birth-with-a-later-stop).
At x the f mark is in the operator. The t mark must be in a
pending argument. This gives the first edge at x. The pending
argument must pop before f, since at f neither mark is in a
previous pending argument. If its selected lookup for t is
before f, at that lookup the f mark must in turn be in a
pending argument. Indeed it was outside the first argument
while it was pending, so cannot now be in the operator
entered from that argument. This gives the next read edge.
Repeat with roles exchanged. Selected lookup times strictly
increase and cannot equal f. A selection for the f mark must
be before f. Hence the process ends with a binding d carrying
t whose selected use w is after f. Its interval and that
of f for t must nest. This gives w > u. No limiting choice
of marks is required for this step.

## 2. Which reads to retain

Index ordinary pushes in order by natural numbers. A sequence s
of targets in this section uses ordinary pushes with s(i) ≥ i.
It need not be strictly increasing. Use three sets.

* M(s) contains b if its selected lookups for s(i) are unbounded,
  i.e. for every n some i ≥ n has S(x,s(i)) with x a lookup of b
  and x ≥ n. Lookups have their own time enumeration.
* U(s) contains x if S(x,s(i)) for arbitrarily large i.
* G(s) contains U(s) and all x with x ↝ b for some b in M(s),
  and nothing else.

These are monotone under thinning. In particular we may take
indices i(j) ≥ j. We do not assume convergence of the selection
choices. Even for a single binding, several different lookups
could each occur infinitely often along s.

**M(s) is unbounded in push order.** Cut at a segment boundary
later than any prescribed finite prefix. Inline the current
finite closure, taking the neutral names as free. The suffix
walk runs from this term with empty stack. A lookup supplied by
the inlined environment is now skipped. Later pushes, pops and
their lookups correspond exactly. Their selections for later
push nodes are unchanged. This follows directly by substituting
the earlier saved values in every later closure, including a
newly saved operand. An inserted expression still uses the
same later transfer when its copy is entered. No later binding
is substituted at the cut.

Use the [finite height tree](binding-suppliers.md#1-two-facts-about-syntax)
of the suffix. An operand entry is a child of its allocating
push. All other steps descend to an immediate subterm from the
preceding visit. Keep the ancestry of the infinitely many
different target pushes in the suffix. Some vertex must have
infinitely many distinct children in this tree, otherwise finite
branching and bounded height give finitely many vertices. That
vertex is a new push. Each such child enters its operand at
a different lookup which carries a target. Indeed the lexical
path through the operand to the target is literal syntax.
Entry from another source would instead follow the edge from
that other allocating push. This gives a member of M(s) after
the cut. This argument also applies with stops as targets.

**Inheritance.** If f belongs to M(s) and S(x,f), then x is in
G(s). Unless x is in U(s), apply the switch at arbitrarily late
targets of s with arbitrarily late selected uses of f. There
are only finitely many d pushed before f. Some one of them
receives a path starting with x and has unbounded selected
lookups on those targets.

**Finishing a path.** Write E(s) for the owners of infinitely
many lookups in G(s). If x ↝ g with g in E(s), then x ↝ b
for some b in M(s). If g itself is not in M(s), the selected
uses of g along s are bounded. Hence some lookup y of g in
G(s) is outside U(s), so y ↝ b for some such b. Concatenate. This preserves the first lookup x.

## 3. A minimal choice

Start with any s. There is a u with G(u) ⊆ G(s) minimal under
inclusion among all sets of this form. We need the following
detail since the choices of the **first** reads can drift.

Let G(s₀) ⊇ G(s₁) ⊇ … . Pick a target fᵢ in M(sᵢ) with fᵢ ≥ i
and let u be this sequence of pushes. Then G(u) ⊆ G(sₙ) for
every n.

* For x in U(u), a selection at any index i ≥ n gives membership
  in G(sᵢ) by inheritance, hence in G(sₙ).
* For g in M(u), arbitrarily late lookups y of this one g are
  selected for fᵢ at indices i ≥ n. Each y is in G(sₙ) by the
  same argument. Thus g is in E(sₙ). Any x ↝ g can be finished
  to M(sₙ), so x is in G(sₙ) as well.

This suffices. At step n, shrink the current set G(sₙ) to one
of the form G(sₙ₊₁) excluding lookup n if possible. Otherwise
keep it. The lower bound just proved is minimal, since a
proper subset of it of the required form would have allowed
exclusion of a missing lookup at its own step. These choices
are existential.

Fix such a minimal G = G(u), and let E be the owners of infinitely
many lookups in G. We use two consequences.

1. For **any** v with G(v) = G, at most one lookup of any given
   owner in G fails to start a path to M(v). Such a lookup x
   must belong to U(v). Thin to targets at which x is always
   selected. The new G is still G by minimality. Every different
   lookup of that owner in G has to start a path to the new M,
   which is a subset of M(v).
2. For **any** sequence v of pushes from M(u) with v(i) ≥ i,
   G(v) = G and M(v) ⊆ E. This is the lower bound proof with
   constant sequence sᵢ = u, followed by minimality.

In particular E is infinite, by §2 and item 2. Choose v as in
item 2 and put C = M(v). Every g in C has arbitrarily late
lookups starting paths back into C by item 1 at v, since
C ⊆ E. The starting bindings and the destinations may all
be required to carry the same sufficiently late targets. To
do so, thin v first. For each binding in turn, thin to absence
of selection, one constant selection, or selections tending
to infinity. An infinite fibre, allowing absence as a value,
gives one of the first two cases. Otherwise every bounded set
of choices occurs only finitely often. Take a diagonal
subsequence with increasing indices. Item 2 still applies,
and for its C all members of any finite subset have selections
tending to infinity simultaneously. In particular these
intervals nest in push order with lookups in reverse order.
For every further subsequence the same C works.

## 4. Return to the original marks

Use the walk and the original chosen sequence of stops of
[binding order §3](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences).
Define G₀ for those stops by the same formulas. Its varying
bindings are exactly the original B. The inheritance and
finishing arguments in §2 work verbatim for these targets.
To start §3 take s to be any escaping sequence of pushes in B.
By inheritance into G₀, every selected lookup for one of these
pushes belongs to G₀. Thus every g in M(s) has infinitely many
lookups there, so by finishing, G(s) ⊆ G₀.

Consequently any path starting with x and ending at a branching
vertex in C can also be finished to B, keeping x. Indeed that
vertex has infinitely many lookups in G ⊆ G₀. This need not use
the same extension on two different paths.

Here is the embedding and the order of its choices. Start at
any root in C. Enumerate the requested edges of the tree and
countably many extra edges to leaves at each vertex, with
parents introduced before children and only finitely many
requests earlier than each request. For example order child
addresses by length plus sum of entries, using even final
entries for children and odd entries for extra leaves, and
breaking ties lexicographically. Extra leaves have no children.
For each request start from the assigned parent with a lookup
in a segment strictly later than all those used so far,
including the root. Such a choice exists by §3 since each
segment is finite. Take a path to C, finishing it to B for
a leaf request. Every new vertex has its pop after the
starting lookup. Hence no new vertex has been used before.
Record all intervening edges and segments before continuing.
This gives the infinite subdivision, with no bound assumed
on the lengths of its paths.

## 5. All translations at once

Fix m ≥ 0. Put c equal to the larger of 1 and the lengths of
the two original comparison paths. Choose a root in C at the
end of a read path of length at least mc. This is possible
by following successive positive paths within C, since pop
times increase strictly. By [path transport](binding-suppliers.md#3-what-the-one-comparison-must-now-do)
the root admits all moves hʲ for −m ≤ j ≤ m. A move of the
source of an edge transports the edge, including the actual
lookup and the pending push. Thus every vertex and edge in
the entire constructed tree admits all these moves. The
choice of moves does not have to be made again for longer
finite subtrees.

Within each replacement path, two different vertices lie
in different rows by the [antichain property](binding-order.md#1-dependencies-in-one-comparison).
Between requests, all new vertices have pops in later
segments than all previous vertices. A row is confined to
a single segment. Thus distinct vertices of the whole
subdivision lie in distinct rows, and nonfixedness makes
the 2m+1 copies vertex-disjoint. The extra leaves all
translate into B since B is closed under the matching.

The common targets for branching vertices can translate too.
For clarity, we may choose v in §3 with its i-th target
at the end of at least i reads. Indeed C already has
arbitrarily deep members for an initial choice of v.
Paths ending at them can be extended to M(u) by finishing,
since C ⊆ E. Thus M(u) has arbitrarily deep members,
necessarily unbounded in push order. Choose targets there
of increasing push order and depth at least i, then thin
as before and use the resulting C. For any fixed j, all
sufficiently late target pushes now admit hʲ.
The [backwards transfer rule, fact 2](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences)
applies to a surviving push as a target. Trace the application node
just before the push. Inlining and deleting references on the way
back only uses survival of this node. The two projections agree
there since no ordinary push on this infinite walk is internal to
a filling. Its outer application is permanent. Descending to Ω
would lose the first display, and descending to either projection
would terminate at a neutral after the two lambdas.
Hence in each translated tree every finite set of branching
vertices carries the corresponding sufficiently late translated
targets. There is no assertion that the targets of the
different trees are one and the same push.

## 6. Tests and limits

A direct edge cannot replace an arbitrary path in the switch.
Use I = λb.b and a free z. Set

    Gₖ = λd.I d,          Dₖ₊₁ = (λj.j) (z z),
    Gᵢ = λd.d Gᵢ₊₁,       Dᵢ₊₁ = λe.e Dᵢ₊₂        (0 ≤ i < k).

Run (λg.g D₁) G₀. The lookup x of g carries the push f at
I d in the last G. The next push t after entering the
argument of I is in Dₖ₊₁. Its mark comes through b, then
the variable d is looked up. Only this last d has a selected
lookup after the lookup of b and an earlier push than f.
The initial g lookup does not carry t. During the exchange
each incoming binding is read once with just the next
argument pending. To reach the last d from x takes exactly
2k+1 read edges. Even k = 1 already needs three.

Run `python3.12 -IB experiments/resolution/binding_trees.py`.
The [script](../../experiments/resolution/binding_trees.py)
compares interval membership with actual pending frames,
using the existing literal substitution marks and machine
trace. It checks the switch on every applicable triple of
two target pushes and a selected lookup. For k = 0 through
49 it checks 1,275 changes including a shortest required
path of length 99. On 15 additional finite traces it
checks 970,783 changes and 2,397,840 unchanged selections.
These are finite controls.

The [Lean input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8043881374)
has SHA-256 `2db8560ca4169c1d16ff5b1f1c95bd909d18d0fdc92a5f679a52de604ed26b58`.
From formal/ on the stated base, Lean 4.33.1 with
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`
reports PASS, with propext, Classical.choice and Quot.sound.
It checks inheritance, finishing, the diagonal lower bound,
minimality and existence of a family E with arbitrarily
late paths into E and to the M of the starting sequence.
It assumes the finite switch, uniqueness, concatenation
and unboundedness of M.

The [additional independent Lean test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8044766366)
extends that input. From formal/ at 7cb7a56, the same command
reports PASS with the same printed axiom lists. SHA-256
`50717b67a058160ea9fc40a909730130c426ea6ec1b8d5558e0b42a536bd1537`.
Under the four assumptions, `sectionThree` checks expansion into
C itself and stability under further thinning. It gives simultaneous
late selections for each finite list. For bindings outside C it
requires only eventual boundedness. The constant or absent
alternative in §3 uses ordinary thinning.

For `route4`, which finishes paths into C back to B, number
pushes and stops together in time order. Lookups retain their
separate order. No lookup has a stop as owner, so the intermediate
owner in the switch is still a push. The suffix proof in §2 works
for any escaping mixture of these targets. Equivalently, one can
start the original test with a sequence of pushes in B and use
the ordinary argument in §4 to connect back to the stops.
Neither test formalizes the machine, the embedding or translations.

Two independent reviews of [eb877b9](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/eb877b9229731f909b262f923dbfc26057336796)
accepted the argument. One checked 3,282 cuts and 33 pairs of
reduction paths. A separate finite check found 1,735,814 changes
of selection satisfying the switch. In a separate set of controls
a direct edge failed in 574,103 of 1,726,244 changes. These are
bounded review checks outside the repository. The command above
for `binding_trees.py` reproduces the project's finite examples.

The remaining question is whether two fixed finite reductions
can move every binding of such an infinite tree, including
the whole pending stacks at its reads. The proof gives
no common length bound for the replacement paths. It does not show
that the branching vertices must be adjacent or all lie
in the original B.
