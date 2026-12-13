# What the two axes leave free

13 December 2026 · TLCA25 / axes · [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89) · base 6de56360b95a3093a1a43bd3f8cbcfc1ae506da3

## Approach before proof

For [Q001](../research/questions/Q001.md), start with the all-input equations of
[C012](../research/claims/C012.md) at one fixed anchor and one depth. Test
postcomposition and precomposition separately. Modify the [C010](../research/claims/C010.md)
injective lift to reserve a second kind of classifier input for pairs. Only
link these inputs to ordinary inputs on the two axes. Define the lifted
anchor uniformly before tying the recursion. Check overlap, periodic lifts,
distinct off-axis fixed inputs and unsolvables. Compare the actual collision
controls in [A046](../research/approaches/A046.md) and [A047](../research/approaches/A047.md).
The target is a counterexample to automatic closure, leaving existence of
better witnesses separate.

## Statement and elementary coherence

Use the [original question](https://tlca.di.unito.it/opltlca/problem25.pdf)
with the [closed solution convention](../research/problem.md). All parameters
and inputs are closed untyped terms, equality means finite β-conversion, and
we count classes. Write F^0 t = t. Assume F X = X and for d ≥ 1

    B(t,X) = F^d t = B(X,t)      for every t.

A collision gives this by C012. For i,j ≥ 0 put

    B[i,j] (u,v) = F^i (B(F^j u,F^j v)).

Both axes give depth d+i+j. Increasing i postcomposes by F. Increasing j
precomposes by F in both slots. These operations commute with one another.
This yields two choices of coherent sequence, but descent to just the sum
of the indices requires F(B(u,v)) = B(F u,F v). That law would force
closure on fixed inputs. Below it fails even at every later output depth.
No claim is made that every choice of B fails.

## A direct test on the canonical example

Take the [independent-group control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/f1e61fa44c17686ef17bde210dd8c3498167f3b5/notes/duplication-groups.md)
§5 and [C022](../research/claims/C022.md). Use its C and canonical X.
In the notation of [Stages](../formal/FrontierResearch/Stages.lean#L156)
write W(t) = λv.v t. For a nonempty finite sequence define

    D(u₁,...,uₘ) = W(λa.stage 0 u₁ (item 1 u₂ (... (item 1 uₘ g₀)...))).

Here the tail for m=1 is g₀, all stages use C's inner classifier data,
and a binds the stage variable. Thus D(t) = C t and D(u,v) is exactly
the control's b. Every entry and partner equals X by C022. Expanding
g₀ once appends X, while [advance](../formal/FrontierResearch/Links.lean#L199)
prepends X. Hence b has both axes at depth one.

**Ordered test.** Equality of two D outputs implies equality of the
ordered words of input classes after deleting every X. In particular D
injects all nonempty words over classes other than X, across all lengths.
Every word with at least two surviving letters gives an output outside
the entire image of C.

Here is the ordinary proof, detailing the change to the
[C021](../research/claims/C021.md) comparison. Give any closed payload t
the empty word if t = X and the singleton [t] otherwise. Give a stage
the word of its payload followed by the word of its tail. A tail at k
is gₖ or the bound name, both empty, or an item at k+1 applied to a
tail at k. In this last case prepend the item's payload word to the tail
word. Only source descriptions receive words. No decision test is needed.

Prove equal words for two stages at the same level with a common reduct,
and likewise for tails, simultaneously by induction on that reduct's
node count. These are the cases of [Links](../formal/FrontierResearch/Links.lean#L44)
with concatenation in the displayed order.

* Stage travel changes a leading payload M into the entry followed by
  an item carrying M. The entry contributes nothing. After travel,
  stage decomposition gives equal operator endpoints and equal tail
  endpoints. Apply induction to the tail child.
* For two visible operators the payloads have a common reduct after
  undoing weakening, so give the same letter or both give none.
  Visible and pending operators cannot coincide. For two pending
  abstractions, rename the opened body as in readOp. The smaller
  common body compares stages with entry payload and a single item
  carrying the old payload followed by the name. Thus induction gives
  exactly the required payload words. Renaming preserves size, and
  the enclosing application and abstraction were removed.
* For tails use [split](../formal/FrontierResearch/Links.lean#L94).
  An early empty stop cannot equal an exposed item application since
  an item cannot reach an abstraction. Two early stops have empty
  words. If gₖ exposes a new item, its payload is the partner, also
  empty. For two exposed applications compare their left children
  as stages and their right children as tails by induction, then
  concatenate left before right.

Confluence and stripping the rigid W and inner binder now give the test.
No cancellation, exchange of letters or converse for internal X's is used.

Choose distinct fixed Y,Z outside X, available by C022. Thus b(Y,Z)
and b(Z,Y) differ and neither is periodic, since a positive return
would put it in the image. The same holds for b(Y,Y) as to nonperiodicity.
C is injective by the one-letter test including the empty case. Hence
C^i b(Y,Z) are pairwise distinct by cancellation, while b(C^j Y,C^j Z)
is constant. This supplies infinitely many classes but **none** is fixed.
For Ω = (λx.x x)(λx.x x), Ω and Ω I with I = λx.x are distinct
unsolvables whose only reducts are themselves. Neither equals the boxed
X by confluence. The same ordered test separates their two orders and
excludes both outputs from the image.

The same proof works without W for [A047](../research/approaches/A047.md)
§4. Its two list ends at each index equal X, and its padded program
equals C, so C012 really does apply there. The displayed depth-one
stage is an alternative witness, with no assertion about the syntax
chosen by replay. For C022 we used the canonical list directly, without
assuming a collision of compiled tags.

## The obstruction can preserve any proposed finite count

**Lift theorem.** For every F there is a single injective H preserving
all periodic classes and their return times by first projection. For
every X,d,B as above there is a witness D at the lifted anchor A and
depth d. On all ordered pairs with neither input equal to A, D is
injective as a function of the pair and its values are outside the
image of H. Thus this failure for chosen witnesses transfers even to
a hypothetical finite example. It requires no second anchor and works
simultaneously for every available anchor.

Use Church pairs with projections L,R as in C010. Use disjoint records

    O(G,u)             ordinary input
    T(G,A,k,u,v)       test input

encoded by nested pairs with distinct Boolean tags and Church numeral
k ≥ 0. Equality recovers each field by projection and distinct tags
cannot coincide. For each closed G define an equivalence on closed u by

    u ~ w iff u = w or both are periodic for G and L u = L w.

This is transitive since periodicity respects conversion. For every
closed G,w form one β-saturated block of the following records.

* Include O(G,u) if u ~ w.
* Include T(G,A,k,u,v) if v = A and G^k u ~ w,
  or if u = A and G^k v ~ w.

The two clauses agree when both apply. Overlap determines the same G
and the same equivalence class of w, so intersecting blocks coincide.
The blocks are uniformly computably enumerable. Enumerate closed fields,
natural k and positive periods, dovetailing finite conversion proofs
for membership including conversion to the record. This uses no negative
test and no requirement that A be fixed. Apply [Statman and Barendregt,
Theorem 1.5(i)](../sources/README.md#one-injective-transformation)
as in C010 to get a closed classifier K identifying precisely equal
inputs or inputs in a common block. By ordinary self-application choose

    H t = ⟨F(L t), K(O(H,t))⟩.

Two equal images imply equal inputs or periodic inputs, in which case
applying H a further common multiple of their periods minus one times
gives equality. Periodic inputs of equal first projection have equal
images by the block rule, hence coincide. For F^p z = z with p positive,
choose w fixed for λr.R(H^p ⟨z,r⟩). The positive iterate is a pair
with components z,w, hence equals ⟨z,w⟩. This proves surjectivity on
periodic classes. Projection intertwines the actions, so the bijection
preserves each return time. In particular let A be the fixed lift of X.

Set

    D(u,v) = ⟨B(L u,L v), K(T(H,A,d-1,u,v))⟩.

On (t,A) the first component equals F^d(L t), the second equals
K(O(H,H^(d-1) t)). These are exactly the components of H^d t.
The other axis follows by the second clause. Off both axes the test
record belongs to no block, so its classifier value distinguishes it
from every ordinary input and every different test record. Projection
proves both assertions. This includes unsolvable arguments such as Ω
and Ω I since A is a pair up to conversion.

By injectivity and fixedness of A, precomposing both slots with H
preserves the off-axis condition. Thus D[i,j] on these inputs lies
in the image of H^i but outside the image of H^(i+1), by cancellation.
Different output depths cannot agree there, even when total depths
match. Different lifted anchors also give distinct outputs at equal
output depth on inputs off both sets of axes, by the A field.
If there are just two fixed classes, repeating the other fixed class
in both slots already witnesses failure. The lift does not assume or
produce three fixed classes in that case.

## Limits and next question

These are ordinary proofs. Only the lift needs the external partition
theorem. No new Lean or computational checks of the mathematics are
claimed. The results refute automatic closure and compatibility of
arbitrary witnesses, including after further iteration. They do not
rule out a special commuting choice or constrain all actual replay
histories. The projection bijection concerns periodic inputs only.
Q001 remains open. Can finiteness force some witness to commute on
fixed pairs, using more than the two equations of that witness?

## Follow-up route for actual histories

Start from the two reductions of loops in [Probes](../formal/FrontierResearch/Probes.lean#L299),
retaining which occurrences came from each initial seed. Compare changing
the cutoff, extending both paths and unfolding both sources before the
join. Build a literal A047 join by reducing the two recursive calls to
the two ends of one list link. Check which of these operations could
repair failure on fixed pairs. Keep the quantifier over all choices of
join separate from the quantifier over all pairs.

## Actual C012 joins and their tables

For distinct i,j with Sᵢ(F) = Sⱼ(F) = X fix two finite reductions
from the loops to one term, with the marks transported as in C012.
Call this history h. Write R for run, Q for the code of F, wᵢ for
the tag, p(t) = λy.y t and A(t) = λr.p(t). The initial loop is
rᵢ wᵢ where rᵢ is the literal seed and Sᵢ(F) = rᵢ wᵢ R Q.
A marked rᵢ unfolds to A(Sᵢ(F)), marking the recursive seed.
Seeds of distinct tags cannot overlap since their halves are normal.
An occurrence newly made by unrelated code is not marked.

For fixed U,V define Tₕ(U,V) by replacing all surviving first marks
by A(U) and all second marks by A(V), then applying the result to
R and Q. This is the actual joint value at **every** sufficiently
large cutoff. Indeed p(U) is fixed for the packed operation since
p(U) R Q = F U = U. Thus [nestFixed](../formal/FrontierResearch/Bohm.lean#L49)
makes each layer substitution A(U) regardless of its depth, and
likewise for V. This argument only removes depths on fixed inputs.

Three facts distinguish choices that might otherwise look equivalent.

1. Extending both paths by the same reduction does not change Tₕ.
   Ordinary contractions carry the two replacements by substitution,
   including copying and erasing. At an unfolding the changed right
   side is A(A(U) wᵢ R Q) = A(U), and likewise on the other side.
   This proves the assertion step by step, including under binders.
2. There is a different actual history h⁺ for the **same** tags with
   the new table equal to F composed with Tₕ. On each side first go from the loop to
   p(Sᵢ(F)), then perform the old loop path in the subterm before
   R Q, under p. The new endpoint is p(D R Q) for old endpoint D.
   Reading the changed endpoint gives F(Tₕ(U,V)). Repeat any finite
   number of times. This operation is on paths, not just contexts.
3. For finite S(F), some history in this sequence commutes on every
   fixed pair exactly when each entry of the original table eventually
   reaches a fixed class. Necessity follows by evaluating the law on
   the pair. For sufficiency take the largest of the finitely many
   hitting times. Axes already have time zero. For injective F even
   one step into a fixed class implies the starting class was fixed,
   by cancelling F. Thus prefixing cannot help there.

In particular if no commuting history exists and S(F) is finite,
**each** history has an off-axis pair whose entry either visits
infinitely many classes or eventually runs around a proper cycle.
A repeated value forces eventual periodicity by determinism.
Finiteness of the fixed set bounds neither alternative by itself in
this argument. When testing finitely many prefix lengths we may even
bring all endpoints to the same term by confluence. Fact 1 preserves
all their tables. Consequently the endpoint alone does not record the
choice of paths.

## A literal collision with indefinitely many different tables

Use F = P from A047 §4, including the padding in the compiled code.
Keep its notation L, J, H, G, tₖ, Pₖ, Qₖ for the list construction,
where H here denotes a stage. The normalizations of the tags and code
there give forward reductions Pₖ →* Sₖ(F), Qₖ →* S₀(F).
Choose any k > 0 and the pair of loops k,0. On each side reduce

    loop i →* p(Sᵢ(F)) →* p(L(Sᵢ(F))).

Use the [forward decoder](../formal/FrontierResearch/Generator.lean#L81)
and discard the padding before contracting the classifier. This leaves
exactly one marked seed inside the displayed payload. No reduction
in that payload is needed.

Within the binder of L, advance the current item at levels 0 through
k−1, always following the old payload into the next item. One step
of this construction puts Jₗ₊₁(M) into the hole in

    Hₗ(Pₗ, (hole) (G tₗ)).

Let E be the resulting surrounding context including the binder of L
but excluding p. At level k expand only the final G tₖ on the left.
On the right advance Jₖ(S₀(F)). The two terms in the hole are now

    Hₖ(Sₖ(F), Jₖ₊₁(Qₖ) (G tₖ))
    Hₖ(Pₖ,    Jₖ₊₁(S₀(F)) (G tₖ)).

Reduce the unmarked Qₖ and Pₖ as above. This is a literal common
endpoint. On the left the current payload is marked and on the right
the stored one is marked. The same syntax made by evaluating a list
end on the opposite path has no inherited mark. All the advances
use [the two forward paths](../formal/FrontierResearch/Links.lean#L199),
with no appeal to a converse of a conversion.

Replacing marks on fixed U,V therefore gives

    Z(U,V) = E[Hₖ(U, Jₖ₊₁(V) (G tₖ))]
    Tₕ(U,V) = F(Z(U,V)).

The final F matters because the join was inside p. The ordered test
above applies at every level. Each surrounding stage contributes
an empty letter for Pₗ and its stored item contributes the inner
word. More explicitly the tail comparison in Links uses a list of
items with ordinary payloads. Here the stored item may itself have
a longer tail. Allow any finite tree of stages, with a tail either
empty as before or a stage at the next level applied to another tail.
Its word is the entire child stage word followed by the remaining
tail word. The same induction works because a stage with arbitrary
tail still cannot reach an abstraction by the eight head rows.
In the exposed application case compare the full child stages by
induction. Travel and a final G expansion still insert ordinary items.
Thus the word for Z is the two letters U,V when both differ from X.
An ordinary L(t) has length at most one. Hence Z is outside the image
of F. This includes the repeated pair U,U with U different from X.

All list ends equal X, so the one-letter test gives injectivity of F.
Consequently the actual output F(Z) is in the image of F but outside
the image of its square. After m prefixes the output lies in the image
of F^(m+1) and outside that of F^(m+2). These tables are all different
and none commutes, even after extending to a shared endpoint. The argument works for every k > 0 without a cost estimate.

## Remaining quantifier

A047 has infinitely many fixed classes. It refutes automatic success
of actual replay and shows why changing only the cutoff, appending
a common suffix, or adding matched outer unfoldings can all fail.
It does not refute existence under finiteness. For a finite candidate
the exact remaining question is whether some pair of colliding tags
and some pair of paths put **every** table entry in the eventual
fixed basin. The maximum argument then gives a single commuting
history. Confluence joins endpoints but does not identify markings
from different prefixes. No argument here controls all possible paths.

## Injective case · approach before proof

Start from pushed 9f5318f and [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89).
Since injectivity removes all delay before fixedness, compare a whole
finite family of histories with its one-step prefix. At a common endpoint
put markings of each tag into rows according to their actual mixed
tables against markings of the other tags. Try maximizing the number
of distinct rows. Test whether marked confluence gives transitive
permutations within each tag in a maximal system. Compare three tags
whose pair symmetries agree, looking for a fixed table under the
prefix action. Check exactly where an extra boundedness assumption
is used and test the result on A047 and on a singleton.

## A bound on distinguishable histories forces a fixed table

**Ordinary theorem.** Suppose F is injective on closed β-classes.
Use any finite set I of n ≥ 2 different tags with the same solution
class X. Call a history good if every value of its table on S(F)² is
fixed. This is equivalent both to eventual fixedness of all entries
by cancellation and to commutation on fixed pairs. We need no test
for deciding β, injectivity, or membership in S(F).

The loops are convertible since each reaches p(Sᵢ(F)) and all
Sᵢ(F) represent X. A configuration consists of a common reduct D and a
finite nonempty list of actual paths to D for each tag in I. For i ≠ j
and paths a,b of these tags, write

    cᵢⱼ(a,b) = T of the history (a,b), as a function on S(F)².

This is a table of β-classes, not just a flag for success. Reversing
the order transposes the table. Two paths for i count as **one row**
if against every path b of every other tag j in the configuration they
give the same table. Write rᵢ for the number of different rows for i.
The table depends only on the two rows by transposition. Repeated
paths and different paths with identical final markings contribute
nothing extra. Depth labels are ignored here by nestFixed.

If **no** pair of tags in I admits a good history then there is a
single finite configuration satisfying

    ∑ᵢ 1/rᵢ ≤ 1.                                                    (1)

In particular some rᵢ ≥ n. More precisely at most b of the tags can
have rᵢ ≤ b, and the arithmetic mean of the rᵢ is at least n by
Cauchy-Schwarz. Thus if every configuration has fewer than n rows per
tag, some actual history is good. The proof gives a finite construction
without any prior bound on row counts.

### Aligning one path without losing the other tables

Two paths of the **same** tag starting at its loop can be extended by
possibly different suffixes to the same endpoint with the very same
marked sites, ignoring depths. Here is the marked confluence argument.
Add a fresh constant c for the marked seed of this tag, initially in
c wᵢ. Allow β and the additional rule

    c → λr y.y (c wᵢ R Q),

with fresh binders and the original closed R,Q. Erasing the color by
replacing c with the literal seed for tag i gives exactly a seed
unfolding. Every ordinary path lifts from this source. A step inside
the marked seed must be its root step since its two halves are normal.
Every other step is an ordinary β-step on the colored syntax since the
seed itself is an application, not a binder. Conversely both kinds of
steps erase to actual reductions, transporting precisely this marking.

For clarity, use parallel β with the constant allowed either to stay
or to expand once. This relation has the diamond property. In the
usual complete development leave variables alone, expand each source
constant once, recurse under binders, and at a source redex substitute
the developed argument into the developed body. For any other
application just develop the children. Every parallel target reduces
in one parallel round to this development. For c the two cases use
expansion or identity. The application case at an uncontracted source
redex uses root contraction in the second round, while the contracted
case uses parallel substitution. Substitution follows by the same
structural induction on the parallel derivation, since the extra rule
is closed. At a source application which was not a redex, keep the
application in the second round even if a binder is newly exposed.
These rounds sequentialize by acting inside first. Thus finite paths
join in the colored syntax, proving the assertion.

Apply this to one designated path in each of two configurations for
the same I. Extend every path of the first configuration by its
designated suffix and every path of the second by its own suffix.
Take their union. The two designated paths now have identical sites
and so agree even against **new** partners. All previously recorded
tables persist within each copy by the common suffix argument above.
We did not synchronize two colors at once.

### A finite enlargement and its symmetries

Given a configuration A, make the following finite enlargement.

1. Include A and its prefixed copy from fact 2 above by joining their
   endpoints with ordinary confluence. All paths of a copy receive
   the same suffix. Tables in the prefixed copy are F applied
   entrywise to the originals.
2. For every ordered pair of paths a,b in the original A of the
   same tag, attach a fresh copy of A by the preceding alignment.
   Align the current continuation of a with the copy of b. Keep
   every earlier path, extending the whole current configuration by
   its suffix. Already aligned sites remain aligned. Only the
   original finite lists index these attachments.
3. For each tag j, choose one original path aⱼ for it. Attach a
   fresh **prefixed** copy by aligning the original aⱼ with the
   prefix of aⱼ in that copy. This is an alignment of one path
   of the same tag, as required. Again retain all continuations.

After these steps each original rᵢ can only increase or stay the same.
Indeed distinct rows retain their distinguishing partner. This works
also in the prefixed copy because F is injective. Suppose no count
increases. In **every** copy the distinct original rows exhaust the
new rows of that tag. Equivalent old rows cannot split in that copy
since there is no room for an extra row. Each copy thus gives
bijections from the old row sets onto the new ones.

Identify the enlarged row sets with the old ones via the first copy.
Let G be the finite group of all tuples of within-tag permutations
preserving all the tables cᵢⱼ. Every unprefixed copy gives such a tuple.
For any two rows of one tag, the corresponding attachment maps the
second row onto the first. Hence G acts transitively on each tag's
rows. The prefixed copy gives a tuple of permutations τ satisfying

    cᵢⱼ(τᵢ a, τⱼ b) = F applied entrywise to cᵢⱼ(a,b).              (2)

No claim that τ belongs to G is needed.

Choose one row aᵢ per tag. In G the fraction of elements g with
gᵢ aᵢ = τᵢ aᵢ is exactly 1/rᵢ by transitivity. If two of these events
overlap then the corresponding table is unchanged by F, by (2) and
the defining property of G. The chosen paths therefore give a good
history. In the absence of any good history the events are disjoint,
which proves (1) in the no-growth case. This replaces the planned
three-tag comparison and needs no Ramsey theorem.

### Why termination requires no bound on the actual rows

Start with one path per tag, possible by confluence. Repeat the
enlargement just described with **all** the paths kept. If (1)
still fails after some rounds and there is no good pair, some
coordinate must strictly increase in each such round. To justify
termination even when some counts grow without bound, one needs
more than strict growth of the sum. The following restriction deals
with this issue.

Let B be a nonempty proper subset of I whose counts stay unchanged
in a round. Keep their rows as defined against **all** tags, including
those outside B. For tags in B every copy still gives bijections,
by the same argument using the retained distinguishing partners.
On these row sets use the group preserving just the tables between
tags in B. It is still transitive on each set by step 2. Choose
j outside B. Use as τ the permutations on B from the prefixed copy
in step 3 aligned at j. They obey (2) within B. If no pair is good,
the corresponding events in G are disjoint. Moreover their union
misses the identity. Indeed, if τ fixed a selected row of i in B,
its table against the aligned path for j would be unchanged by F.
The two j paths have literally the same marks in the enlargement,
and the two i rows agree against every partner there. This would
give a good history for i,j. Thus

    ∑ over i in B of 1/rᵢ < 1.

This strict inequality matters even for one stationary coordinate.

For an explicit bound, sort the counts increasingly at the start
of a round with total reciprocal sum greater than one. Take the
shortest initial segment whose reciprocal sum is at least one.
Some count in it must increase by the preceding argument, or by
the full group argument if it is all of I. Before the kth term
of this segment the deficit from one is positive and at least
1/(r₁⋯rₖ₋₁), since that product clears denominators. The whole
remaining sum is at most n/rₖ. Hence rₖ ≤ n r₁⋯rₖ₋₁ and by induction
rₖ ≤ n^(2^(k−1)). Set M = n^(2^(n−1)). Each such round increases
the sum of the counts truncated individually at M+1 by at least
one. It starts at n and is at most n(M+1). Thus after nM rounds
(1) holds if there is no good history. The construction itself
does not need to sort or compare any rows. Once (1) holds it
persists. This proves the theorem.

With a supplied complete finite representative list one can search
for a good pair in this finite configuration by dovetailing conversion
proofs for its entries. No negative test follows. The bound concerns
enlargement rounds, not the lengths of the confluence paths, the
number of paths kept or the cost of checking β.

### Consequences and controls

* If F has finitely many fixed classes, infinitely many tags share
  a solution class. If no history is good, taking arbitrarily many
  of these tags forces unbounded numbers of distinguishable rows.
  More precisely, if rᵢ is bounded above by bᵢ for every finite
  configuration containing i from that family, the sum of 1/bᵢ over
  every finite subfamily is at most one. An infinite bound counts
  as zero contribution. This tests simultaneous histories, not
  the number of fixed classes or the number of independent sites
  for one marking.
* On a singleton fixed set all entries equal the anchor and one row
  suffices. In A047, even for just k and 0, the explicit nonperiodic
  table gives unbounded rows for **each** tag. Align the paths for
  tag 0 from any finite number of differently prefixed copies, one
  at a time. Against this single common marking the k rows have
  different values. Reverse the roles for the other statement.
  This does not assert that all A047 histories fail.
* Injectivity enters the enlargement proof to keep distinguishing
  partners in prefixed copies. The same counting proof works
  whenever the output action preserves the relevant inequalities.

### A limit of the counting step

Even two possible tables need not bound the rows in the abstract
permutation argument. Here is a finite-set model of the table and
alignment rules only. It is **not** a λ-term or a system of β paths.

Take two fixed labels X,Y and two more labels exchanged by a permutation
fixing X,Y. Use two tables with unit X on the two fixed labels,
putting one or the other exchanged label at (Y,Y). Number tags from
one. Give tag i rows all binary strings of length i. For i < j
choose the table by the exclusive-or of bit i of the two rows,
counting bits from one. Transpose for the reverse order. Prefixing
flips just the last bit of each row, thus exchanges every table.
Adding one common infinite binary sequence modulo two, truncated to
each length, preserves all tables and acts transitively for each tag.
This allows two copies to be combined with any single requested
alignment by translating one copy. No table is good. For the first
n tags a full configuration has 2^i distinguishable rows at i < n
and 2^(n−1) at n, since its last bit is not tested. The sum in (1)
is exactly one. All earlier bits are tested against the corresponding
shorter tags.

This control shows why a finite palette alone does not finish the
symmetry argument. It does not preclude using more of β-reduction.
The missing implication is a restriction on the **different effects**
of paths for the same tag. I have no proof that finiteness of S(F)
imposes such a restriction, or a finite nonsingleton λ-example.

### One fixed test pair and the role of cancellation

There is a more concrete consequence in the finite injective case.
Let s = |S(F)| ≥ 2, d = (s−1)². For i and an ordered pair U,V
outside the anchor (allowing U = V), count distinct rows using
**only** the value cᵢⱼ(a,b)(U,V) against each possible partner b
from another tag in the configuration. Write this count as rᵢ(U,V).
The tag under test always supplies the first input. The axes agree
automatically. Hence

    rᵢ ≤ product over the d pairs of rᵢ(U,V).

Suppose no good history exists. In the configuration from (1) at
least n/2 tags have rᵢ > n/2 for n ≥ 2. Indeed, at most n/2 can be
at or below n/2. For each tag above that threshold some pair gives more than
(n/2)^(1/d) rows. Thus a **single** ordered pair has that property
for at least n/(2d) tags at the same endpoint. Take arbitrarily large
n from a single infinite collision family. By the finite choice of
pairs one pair works for unbounded n. The distinguishing partners
can depend on the rows. For s = 2 there is only the repeated pair
Y,Y, so no product loss at all. This is a necessary condition on
actual histories of a finite counterexample with no good choice.

The counting argument can also be used before the
[C010 reduction](../research/claims/C010.md). For arbitrary F with
finite S(F), identify output classes u,v when F^k u = F^k v for
some common k ≥ 0. This is an equivalence by increasing any two
witnesses to their maximum. F acts injectively on the quotient by
adding one to the witness in the cancellation direction. Now count
rows using tables in this quotient. A table unchanged by the
induced F has each original entry eventually fixed, since it
identifies u with F u. By finiteness one common prefix length then
gives an actual good history. Thus in the absence of any good
history (1) holds even for these coarser rows. For injective F this
quotient changes nothing. This comparison does not transport
histories through the periodic-class bijection of C010.

## Two fixed classes · approach before proof

13 December 2026 · [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89)
· follow-up from 79ab0fd47da8ad54a391fece7786ced04d5bfd8c.

Start with the periodic-class lift of C010. Insert a second, injective
classifier in its right coordinate. Give this outer classifier all
closed inputs as list ends, each linked only to itself. For any two
colliding C012 loops, follow both into the same pair shape. Join the
left components separately. In the right components use the two
different paths through the list position for their common label.
Test whether changing both marked payloads can produce an outer
classifier value. Use the stage weights of C021 for that test. If the
mixed output has finite image depth, prefix and align the actual
paths to get arbitrarily many rows even with just one partner tag.
Check what this would imply about a bound conditional on exactly two
fixed classes, without assuming such a count occurs.

## Any attainable nonsingleton count allows unbounded rows

**Ordinary theorem.** For every closed F there is a closed H injective
on all closed β-classes, with first projection giving a bijection of
periodic classes preserving all return times, as in
[C010](../research/claims/C010.md). If H has at least two fixed
classes, the following holds for **every** i ≠ j with
Sᵢ(H) = Sⱼ(H) = X and **every** fixed Y ≠ X.

For any positive m, one actual C012 common endpoint admits m paths
for i and one path for j giving m different mixed outputs on (Y,Y).
It can simultaneously have m rows for each of the two tags, and
indeed for each tag in any finite collision family of size at least
two. All comparisons use pure β and the original untyped closed
solutions. Here and below a lower bound of m allows additional rows.

Consequently the following statements are equivalent.

1. No closed combinator has exactly two closed fixed classes.
2. Every injective closed combinator with exactly two such classes
   has **some** pair of distinct colliding tags for which the row
   count of the first tag is bounded over all configurations of
   just that pair. The bound may depend on both the program and
   the pair.

Indeed 1 implies 2 vacuously. If 1 fails, apply the theorem to any
witness. Among even the first three tags of H some two collide.
Every colliding pair fails the proposed bound. The same argument
works at each finite count greater than one, replacing three by one
more than that count. This does not exhibit an attainable finite
count above one. It identifies how strong even a nonuniform bound
would be. It does not say that a suitable choice of representation
could never have bounded rows.

### One classifier suffices

The outline used a second classifier for diagonal links. We can
put those links directly in the classifier that implements C010.
This makes the selected reductions explicit.

Write ⟨u,v⟩ = λs.s u v with s fresh and L and R₂ for its two
projections. In the rest of this proof R still means the C012
decoder. On closed inputs use the equivalence ∼ that keeps equality
and, in addition, relates

    ⟨G,u⟩ ∼ ⟨G,v⟩

when u and v are periodic for G and L u = L v. Take this description
up to β on both sides. Equal pairs have equal components by projection.
Thus two nonequality links sharing a middle class use the same G
and agree on the projection class, proving transitivity. All tests
here are positive finite certificates, including choices of positive
periods and conversion proofs.

Take the literal [C021](../research/claims/C021.md) classifier K
with list ends Pₖ,Qₖ enumerating these links and also **every**
diagonal pair M,M. Then

    K M = K N   iff   M ∼ N.

Indeed the least equivalence in C021 contains every required link
and is contained in ∼. In particular the extra diagonals do not
change the kernel. The enumeration is independent of F and H.

For detail, use a natural index for either a closed syntax M or
a tuple G,u,v with the finite certificates just described. In
the first case output M,M. In the second valid case output
⟨G,u⟩,⟨G,v⟩. On invalid codes output I,I for I = λx.x. There is
no wait for a proof. Use the [list parameters](../formal/FrontierResearch/Stages.lean#L134)
t₀ = ⟨zero,true⟩, s t = ⟨succ(L t),true⟩ and
d t = ⟨L t,false⟩ with Church numerals and Boolean selectors.
The closed E reads the indicated side of the output at L t.
For a concrete implementation by representability, finite syntax
trees, substitution, finite path checks and the program constructors
are calculations on naturals by bounded iteration or recursion on
smaller codes as in [A047 §4](../research/approaches/A047.md#4-make-the-entire-padded-sequence-agree).
Produce the normal Church tree of the compiled selected term.
Apply it to the four closed combinators J,S,K₀,I of that decoder
(K₀ here is the constant combinator). The [forward compilation](../formal/FrontierResearch/Generator.lean#L52)
and decoding give the selected term. Thus Pₖ = E tₖ and
Qₖ = E (d tₖ) have exactly the required classes. This works for
unsolvables too. Only the syntax computation evaluates a code.

### The lift and its actual paths

Expand the template

    D = λh t.⟨F(L t), K ⟨h h,t⟩⟩       H = D D
    A(t) = ⟨H,t⟩.

Here A is a pair constructor local to this proof. Two head steps
give H t →* ⟨F(L t), K A(t)⟩. The proof of C010 now applies directly.
Equal images imply either equal inputs or two periodic inputs.
In the latter case take a common multiple q of their periods and
apply H another q−1 times. Thus H is injective. Periodic inputs with equal
first projection have equal images by the list, hence coincide.
For F^p z = z with p positive, choose w fixed for
λr.R₂(H^p ⟨z,r⟩) by self-application. The positive iterate is a
pair with components z,w. Hence ⟨z,w⟩ is periodic. Projection
intertwines H with F, so the bijection respects all return times.

Fix i,j,X as in the theorem. Write Sᵤ for Sᵤ(H) and Q for the
compiled code of this exact H. In each loop, u = i or j, use

    loop u →* p(Sᵤ) →* p(H Sᵤ) →* p(⟨F(L Sᵤ), K A(Sᵤ)⟩).

Here p(z) = λy.y z. As in the earlier A047 join, the second path
unfolds the recursive call once and uses
[readPackRed](../formal/FrontierResearch/Generator.lean#L81)
without touching the new recursive argument. The last path copies
the marked argument into the two displayed components. There are
no inherited marks in H itself. Join the first components by
confluence since Sᵢ = Sⱼ. Keep this join separate from the second
components, which are under the same rigid pair binder.

Choose a diagonal position k with Pₖ = Qₖ = A(X). Equality here is β-conversion.
For the second components reduce K to its literal abstraction on each payload.
Use the stage notation

    gₗ = G tₗ,     Jₗ(M) = stageₗ(M,gₗ)

from [A047 §2](../research/approaches/A047.md#2-follow-one-input-of-a-list-classifier).
Here G denotes the classifier's tail program. At each level l < k
advance on both sides, following the old payload into J at the next
level. This places the next item into the hole of

    stageₗ(Pₗ, (hole) gₗ).

At k expand only gₖ on the i side and advance on the j side.
By [the two head paths](../formal/FrontierResearch/Links.lean#L199)
the two subterms now read

    stageₖ(A(Sᵢ), Jₖ₊₁(Qₖ) gₖ)
    stageₖ(Pₖ,    Jₖ₊₁(A(Sⱼ)) gₖ).

For k = 0 there are no surrounding stages. Join A(Sᵢ) with Pₖ
and separately Qₖ with A(Sⱼ) by confluence. These reductions take
place at disjoint positions. Together with the first-component join
they give actual forward paths from the two loops to one endpoint.
The copies arising from list entries have no inherited marks, even
if they become syntactically identical to a marked term.

On replacing the i marks with λr.p(U) and the j marks with λr.p(V)
for any fixed U,V of H, the two joined payloads have values A(U)
and A(V). Indeed the marked Sᵢ becomes (λr.p(U)) wᵢ R Q = H U = U,
and the common suffix transport for one color applies to its path
inside A(Sᵢ). The other side uses V. No opposite color entered
either payload position. Write Z(U,V) for the changed **pair**
inside p. The actual readout is

    T(U,V) = p(Z(U,V)) R Q = H(Z(U,V)).

In particular the first component need satisfy no mixed equation.

### Reading the changed right component

Assign w(M) = 0 if K M = K A(X), and 1 otherwise. This is a
mathematical weight, not a decision procedure. It respects β and
all links. For each fixed U ≠ X, w(A(U)) = 1. Otherwise the kernel
would give equal projections of U and X and the periodic bijection
would identify them.

The [C021 stage comparison](../formal/FrontierResearch/Links.lean#L132)
works for the following finite descriptions, which allow the stored
stage itself to have a tail. Give a stage at l with payload M and
tail B weight w(M) + weight(B). At level l the final gₗ or a fresh
tail variable has weight zero. If a stage D at level l+1 is applied
to a level-l tail B, the resulting level-l tail has weight

    weight(D) − w(Pₗ) + weight(B).

These are weights of source descriptions. For two stages at the same
level having a common reduct, the weights agree, and likewise for
two tails at the same level. Here are the induction checks for the
extension, using the head rows in A047 §2. Induct simultaneously on
the node count of the common reduct.

* A complete stage block pushes its payload into an ordinary next
  item and puts Pₗ at the front. The subtraction cancels this addition.
  A pending operator at row seven has, under its binder, exactly the
  pushed stage with a fresh final variable in place of the old tail.
  Its body thus has weight w(M) for current payload M. Two such
  operators compare on smaller bodies. In the visible rows compare
  the payloads by their common reduct under the head variable.
  Pending and visible operators have different outer constructors.
  Compare the separate last arguments as smaller tails in both cases.
* A final gₗ exposes Jₗ₊₁(Qₗ) gₗ at zero cost in weight since
  w(Qₗ) = w(Pₗ). An early stop before this exposure has an operator
  that can reach a binder. It cannot match a stage applied to a tail,
  since the stage head rows preclude a binder reduct for **every**
  supplied tail. A final variable also cannot match that application.
  Two early empty stops both have weight zero. For two exposed
  applications compare the smaller left stages and right tails,
  subtracting the same w(Pₗ) on each side. This is where induction
  uses the whole stored stage, even when it is not an ordinary item.

The abstraction in the changed right component of Z(U,V) now has
body weight

    w(A(U)) + w(A(V)) − w(Pₖ).

Indeed each surrounding stage contributes w(Pₗ) and subtracts
exactly that amount. The chosen Pₖ has weight zero. If both U and V
differ from X, the displayed value is two. Every K M has a literal
abstraction with body weight at most one. Confluence and stripping
the binder exclude equality. Thus Z(U,V) lies outside the entire
image of H, as the right projection of an H output always lies in
the image of K.

It follows by injectivity that after m matched prefixes the actual
mixed value lies in the image of H^(m+1) and outside the image of
H^(m+2). In particular these values are pairwise different, even
using only U = V = Y. They never reach a fixed class. If either
argument is X, replay instead gives the other fixed input, as required.

Take the first m choices of prefix length starting at zero. Align
their j paths one at a time by the one-color confluence proof above,
extending every earlier path by its common suffix. One j marking
now distinguishes all m i rows. Reverse the roles for the other
bound. To combine finitely many such constructions for tags at the
same anchor, join their uncolored endpoints by confluence and carry
all paths forward. Each comparison keeps its two marks and its
value. This establishes the theorem.

In fact start from **any** prescribed finite configuration of those
tags. For each of its paths b of tag j and each other tag i, attach
the m prefixed joins for i,j by aligning their j paths to the current
continuation of b. Each attachment extends the entire current
configuration by one common suffix on its side. At the end, against
each prescribed b there are m distinct effects for i. The original
endpoint has moved by a single common suffix. Thus requiring an
arbitrarily long specified initial history on the partner cannot
by itself bound the rows. This does not claim a bound fails at every
fixed endpoint, which has only finitely many subsets of sites.

### A nonvacuous infinite test of the lift

We can also force every tag to collide in an unconditional example
with infinitely many fixed classes. This checks the path construction
without requiring an example at a new count.

Use the notation of [A047 §§3–4](../research/approaches/A047.md)
for a **different** classifier F = C_E, with Church indices,
successor and constant-zero partner. Let H(F) mean the literal
D D template above with this F inserted. The classifier K in that
template is already fixed independently of E. Use the A047 templates
w(t) and T(u,Q) for the tag and the decoded tagged solution,
respectively. In this paragraph w is the tag constructor, not the
weight. Write q(M) for the normal tree of the compiled syntax of M.

Make the following change to A047's code generator. On a code of a
closed B return the normal tree

    g ⟦B⟧ →* q(H(C_{B ⟦B⟧})).

This only replaces one fixed outer syntax template in the finite
calculation of A047 §4. Use its same fallback on malformed input.
Set

    B₀ = λb t.L (T(w(t),g b))        E = B₀ ⟦B₀⟧
    F = C_E                          H = H(F)
    U(t) = L (T(w(t),q(H))).

The projection L is the first Church projection throughout.
Expand the templates before binding. The code substitution uses
the syntax of B₀ as data and does not call g to build that syntax.
The path E t →* U(t) has bounded cost independent of t because the
code input to g is fixed and t need not be reduced. Also

    U(t) →* L (H T(w(t),q(H))) →* F U(t) → L_E(U(t)),

where L_E is the literal output abstraction of F. The first path
is the forward decoder on the recursive call. The second unfolds
D D and projects the first component, ignoring the other one.
Again they have a single bound independent of t. In particular
no evaluation of w(t) or of K is needed. Use E t and U(t) for t
among the indices and their literal partner expressions as the
competitors in A047 §3. They include every end and the displayed
paths give the required uniform comparison to L_E of a competitor.
The separation theorem yields infinitely many fixed classes of F,
hence of H.

On the other hand E tₖ = L Sₖ(H) by normalization of the tag,
and E (d tₖ) = L S₀(H). These projections are fixed by F. Since
F identifies the two ends, their fixedness makes the projections
equal. Uniqueness of the periodic lift gives Sₖ(H) = S₀(H) for
every k. Thus the row conclusion applies at every tag pair here.
On the singleton control there is no second Y, and every row is
identical on the only fixed pair.

### What is still open

No new finite count follows. A universal row bound for the two-class
case would already exclude that count. The construction does not
exclude good histories even for the very same tags that have
arbitrarily many distinguishable bad ones. The next question is
whether one can select a restricted family of paths with small row
counts while retaining the prefix and alignment operations used in
the counting proof.

## Restricted histories · approach before proof

13 December 2026 · [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89)
· continuation from 0cbb40bddc0775f8a4826e66b4032b291c9d1320.

Distinguish closure under all continuations from permission to select
a single alignment. For the latter try to rule out **every** good
history of the preceding lift. Decorate each seed unfolding with an
erasable wrapper recording the whole next closed call. Force many
levels of the right classifier on both paths by confluence with
these decorations. Late wrappers from distinct colors should be
disjoint. Read the visible payload positions in any classifier
reduct, including under pending binders. If the two distinguished
positions separate, test the mixed weight. If they coincide, descend
to the next pair and repeat. Check the final readout, prefix growth,
and exactly what closure is needed for a row bound.

## Every history of the lift has finite image depth off the axes

**Ordinary theorem.** Use the exact H = D D and K of the preceding
section. Suppose i ≠ j and Sᵢ(H) = Sⱼ(H) = X. Take **any** C012
history h from these two loops. For any fixed U,V of H with U ≠ X
and V ≠ X, its table value Tₕ(U,V) is outside the image of H^(n+1),
where n can be any positive integer at least the number of inherited
seed unfoldings on each of the two paths. Counting all ordinary
contractions on each path instead also works. There is no dependence
on the choice of U,V in this bound.

In particular no off-axis entry ever repeats under H. A repetition
would give periodicity by injectivity, and a periodic point has
preimages of every depth. This strengthens the preceding construction,
which selected particular paths. The original problem and the existence
of a finite count above one remain open.

### 1. Remembering a whole recursive call

Work with one tag i at a time. The following temporary syntax is for
tracking reductions only. Erase it before taking any β-class. Use
constants c_d and unary brackets [M]_d indexed by natural d. Start
with c₀ wᵢ. Erase c_d to the literal seed of tag i, and erase a
bracket to its contents. In addition to β allow

    c_d → λr y.y [c_(d+1) wᵢ R Q]_(d+1)
    [M]_d N → M N.

Here wᵢ,R,Q are the original closed tag, decoder and code of H.
These are ordinary finite expressions up to fresh binder names.
The first step erases to exactly the seed contraction. The second
step erases to no change. A bracket may be removed only when it
is the operator of an application. We allow reductions inside it.
Each bracket in a reachable term encloses a closed expression.
This holds at creation and is preserved because substitution from
outside cannot change closed contents. A bracket is never itself
a binder.

Every ordinary path lifts. At a seed represented by c_d the only
possible internal contraction is its root, by normality of the two
halves. At an ordinary redex descend through transparent brackets
to the application in question and peel any brackets around its
operator to expose the lambda. Then contract. Conversely, erasing
any path gives an actual path, omitting idle steps. Its c occurrences
are exactly the inherited marks for that path. Their depths are the
usual generations from C012.

**Confluence with brackets.** Take parallel β and structural parallel
steps inside brackets. Also allow the displayed constant expansion
once at a source constant, and a parallel peel

    [M]_d N ⇒ M′ N′     if M ⇒ M′ and N ⇒ N′.

In complete development use the expansion at a constant, recurse
inside a bracket, and use M* N* at a source peel. At a source
β-redex use the developed body with the developed argument
substituted. Otherwise develop an application componentwise.
Every parallel target steps in parallel to this development by
structural induction. At a source peel, a retained application
can peel in the next round, while a peeled target takes the two
child steps with no root action. At a constant either expand or
stay. At a β-redex use parallel substitution on the contracting
branch, or contract the retained redex in the next round. Parallel
substitution holds by induction on the derivation, with the new
closed constant rule invariant under substitution and the peel
using the substituted child derivations. A source application
with neither root rule simply uses component steps even if a new
redex appeared. Thus parallel steps have diamonds. They sequentialize
by acting inside first, and include every single step. This proves
confluence for the finite paths used here.

### 2. Two paths at the same ordinary term

Lift the given paths separately from their respective loops. At the
common endpoint forget the decorations only for matching positions.
From here onward transport both histories along the same ordinary
suffix. Call a bracket late if its index exceeds n. Initially there
are no late brackets since an index increases only by an inherited
unfolding. In each decoration protect the positions of all constants
and all late brackets, treating a bracket as occupying its content's
position after erasure.

**Disjointness.** No protected position of one color is equal to,
inside or above a protected position of the other. Initially this
follows from distinct tags and normal proper subterms of the seeds.
For a common suffix, peel steps only remove protection. At a constant
expansion any new protection is inside the old protected region.
Ordinary steps within a surviving late bracket stay within that
region. At a step outside the protected regions, each encountered
outermost protected piece is closed and is copied, retained or
discarded whole. In particular substitution cannot put a piece of
the other color into it. For an application consuming a bracketed
operator, first peel all brackets needed to expose the binder, then
apply this argument to the remaining pieces. A constant erases to
an application, so cannot itself supply that binder. These cases
also cover a contraction at the erased root of a bracket by reducing
inside the bracket. This proves disjointness by induction. It uses
the inherited colors, never a search for all equal subterms.

**Forcing specified paths.** We may now require the final decorated
term on each side to be a reduct of any one specified decorated path
from its own source. First use decorated confluence on the i side,
taking the suffix from our given endpoint and lifting its erasure
on the j side. Then do this on the j side and lift the erasure back
on the i side. The first requirement persists by transitivity.
The suffixes on the two ordinary paths agree throughout. Extra
peels on one side need no action on the other. Thus disjointness
persists, and the table is unchanged by the common suffix property.
This does not identify markings from unrelated paths to one endpoint.

### 3. Payload slots at an arbitrary classifier reduct

We need a substitution property of the actual endpoints in addition
to equality of weights. Use exactly the generalized stage and tail
descriptions and weight w of the preceding section, with the same
anchor X. A tail ends in gₗ or in a fresh tail variable z at its own
level l. When using z, require it only once at the end of that tail,
never inside stored child stages. In a head row with a pending binder
a new variable of this kind is opened locally. All ordinary payloads
are closed. A fresh inert symbol can also be used as a placeholder.

**Slot lemma.** In an endpoint of a stage reduction there is a finite
list of disjoint payload positions. It is determined by the endpoint
at the given level, independently of the source history. The same
holds for a tail. If at these positions we replace the actual closed
payloads M by arbitrary closed M′, the result converts to a generalized
description of the same kind and level, of weight

    old source weight + sum over changed positions of (w(M′) − w(M)).

For a tail ending in z, or a stage with that final tail, the new
description retains that single final z. In particular converting
the changed endpoint does not require recovering the source syntax
of a changed payload.

Here is a simultaneous induction on endpoint size. Use the exact
[head rows](../research/approaches/A047.md#2-follow-one-input-of-a-list-classifier)
and [position calculation](../research/approaches/A027.md#2-a-record-of-the-positions).
A complete block preserves weight. Factor the stage path into complete
blocks, a stop in rows zero through seven and the restricted suffix.
The last argument always descends independently from the current tail.

* For an application operator (rows zero through six), take its last
  argument a M, selecting M, and recurse on the separate last tail.
  M is a reduct of the current payload. The rest of that operator
  is independent of this payload in these rows. Therefore replay
  the same head row and reductions in the rest of the operator
  starting with M′ instead. With the reconstructed tail this gives
  the required conversion and exactly the displayed difference.
* For a binder operator (row seven), open with fresh z, selecting
  recursively in the body and independently in the last tail.
  If the current payload is N, the body source is

      stageₗ(Pₗ, Jₗ₊₁(N) z).

  Its weight is w(N). By induction the reconstructed body ends in
  exactly one z. Apply its abstraction to the reconstructed last
  tail. Contracting replaces that final z by this tail, adding its
  weight once. This also proves the single-variable assertion if
  the last tail itself had a different free final variable.
* At an exposed tail application, recurse on the left stage and
  the right tail. The constant subtraction w(Pₗ) is unchanged.
  If a final gₗ exposed its first item, use the zero-weight expansion
  from the preceding comparison before recursing. An early stop of
  gₗ gives no slot and converts back to gₗ. A final variable also
  gives no slot.

All recursive calls are on proper children, opening a binder only
by renaming. The parsing choices agree for two histories because
the application and binder operator cases are disjoint, and the
early tail operator can reach a binder whereas a stage cannot.
This last test need not be decidable. Selecting M stops at its
root, without descending into it. The weight law follows since
the only payload reductions in the visible case preserve β-class.
The same analysis permits an inert placeholder in place of a closed
payload, or one can apply the positions argument without weights.

**The original payload.** In a reduct from a single item J₀(M),
there is exactly one distinguished slot carrying a reduct of M
from the initial payload occurrence, regardless of reductions of
other identical syntax. To see the actual ancestry, freeze this
occurrence at a fresh symbol x in a x. The enclosing a is the fresh
classifier variable under its outer binder. The subterm a M cannot
contract at its root or supply a binder to an application. The
outer binder is retained. Consequently any path can be replayed
with x, omitting steps inside the protected payload copies, recording
the actual internal paths separately. Steps outside copy or erase
a whole a M, and M is closed. In the path with x the endpoint has
one x, at a selected slot. Indeed in the same induction a complete
block moves the payload once into an item. The visible row keeps it
once and the pending row has it once in its body. Stored children
and the final tail separate, and the unrelated list ends and head
programs contain no x. This proves the assertion even for a path
that reduced inside the operator before supplying its arguments.
Restoring the actual payload does not change the parsing. The head
rows and the tail incompatibility used in parsing still apply, and
the parser never inspects the inside of a payload.

In particular, in the literal classifier abstraction on A(B) =
⟨H,B⟩, any decorations initially confined to B in that input remain
in this one distinguished slot. There the pair reduces only in
its two components, as its body has a bound variable head. A bracket
around B cannot be peeled at the pair's second argument position.
This uses the literal outer abstraction after supplying the input,
not an assumption that arbitrary β-convertible syntax shares the
same decorations.

### 4. Following the right components

Use the forcing of §2 with the following two finite paths, one per
color. For tag i abbreviate c_d wᵢ R Q by B(d). First unfold the
loop and consume the tag to get p([B(1)]₁). Inside a bracket,
unfold the next call and use the forward decoder as before. This
gives

    B(d) →* H [B(d+1)]_(d+1).

Here H is applied to the bracketed argument. No peel is required
on that argument. Unfold the literal H, exposing the pair with first
component F applied to the projection of that argument and second
component the literal classifier abstraction on

    A([B(d+1)]_(d+1)) = ⟨H,[B(d+1)]_(d+1)⟩.

Supply the classifier payload so its occurrence is already guarded
by a. Repeat only in the displayed second argument of this inner
pair, for d from 1 through n in all. The same construction uses j
on the other side. These are ordinary reductions with the tracking
rules, not expansions by conversion.

In every further decorated reduct the outside p and the exposed
pairs stay in place. The first bracket is an argument to the bound
variable of p. At each following level §3 gives a distinguished
slot inside the right classifier abstraction. It contains the inner
pair and the next bracket at its second argument. Thus we have a
chain of n+1 surviving brackets on each side. This follows by
induction down the selected slots. The path inside each retained
payload is itself a reduction of the supplied payload. Other copies
of a bracket in a **left** component are irrelevant. In the right
component all marks of that side are confined to the selected slot.

Erase the decorations at the endpoint obtained by forcing both
paths. Compare the chains from the outside inward. The first
brackets have the same erased address. Whenever the current brackets
agree in address at a level d ≤ n, their contents are the very same
ordinary pair. Compare the two distinguished slots in its common
right component by §3. They either coincide or are disjoint. If they
coincide the next bracket addresses agree, since the second argument
of the inner pair is at a fixed syntactic position. This cannot
happen at all n levels. The brackets with index n+1 would coincide,
contradicting disjointness of late brackets. Let d be the first
level where the slots differ.

At each level through d denote the common erased bracket contents
after both changes by Zₗ, with l starting at 1. Changes mean replacing
the surviving constants of each color by λr.p(U) or λr.p(V),
respectively, at their erased seed positions. The ordinary pair
shapes used here survive the changes because the marks are in
their components. On each side the selected call before changes
represents X. With its own color changed alone it represents U or
V, respectively. Indeed the supplied call B(l) erases to Sᵢ or Sⱼ, its changed value before further steps is
H U = U or H V = V, and every subsequent step preserves that
changed value. Expansion respects it by fixedness, and peeling
does nothing on erasure. The internal paths along the selected
slots start from precisely these calls.

At level d both distinguished slots initially have weight zero,
since their payloads represent A(X). They are disjoint, with each
color confined to its own slot within this classifier. Thus after
the changes they represent A(U) and A(V), both of weight one.
There are no other changes in this right component. Its original
source weight was zero. By the slot lemma the changed body converts
to a generalized stage of weight two. By the preceding section's
weight comparison it cannot be the body of a K output up to β.
Hence Z_d is outside the image of H.

At each l < d the slots coincide. The right component of Zₗ is

    K A(Zₗ₊₁)    up to β.

For clarity, use the i side's frozen-payload path of §3. Neither
color changes anything outside that slot in this right component.
Inside the selected pair neither changes the first argument H or
its reduct. The second argument is now Zₗ₊₁. Substituting the changed
pair at the single surviving x gives exactly the required conversion
from the classifier abstraction with that input. This argument uses
a single distinguished position, not an inference from its weight.

The map t ↦ K A(t) is injective on all closed classes. By the kernel
calculation equal labels imply either equal inputs, or two H-periodic
inputs with the same first projection, which are equal by C010's
lift argument. Consequently at l < d any equality Zₗ = H t forces
t = Zₗ₊₁ by right projection. If Z₁ were in the image of H^d,
successive cancellations would put Z_d in the image of H. This is
impossible. Finally Tₕ(U,V) = H Z₁ by reading the outer p, since we
extended the two original paths by a common suffix. Injectivity
excludes membership in the image of H^(d+1), hence also H^(n+1).
This proves the theorem.

### 5. Restricted families with freely chosen alignments

Fix two distinct colliding tags and another fixed class Y ≠ X.
Consider any nonempty family of finite configurations for those
tags. Require only the following operations.

* Prefix all paths of a configuration as in fact 2, retaining the
  resulting configuration in the family.
* Given two configurations and a chosen path for tag j in each,
  admit **some** configuration extending both by one common suffix
  per configuration, with the two j markings aligned. Retain all
  paths in each copy, or at least all their resulting markings.
  Additional paths are harmless.

It is enough to allow this alignment against the successive prefixes
of one initial configuration, always aligning its chosen partner
with the previously retained one. No arbitrary choice of suffix by
an opponent, closure under every reduction, or alignment at tag i
is required. The same argument works when more tags are present.

Choose a history from the initial configuration, with entry
W = Tₕ(Y,Y). Its prefixes have entries W,H W,H² W,…, all different
by the theorem. Align the j paths successively. At every finite
stage a single j marking witnesses all these different values
against the retained i paths, since common suffixes preserve the
tables and identical markings have identical effects. Thus even
these restricted configurations have unbounded rows at i. The
argument is symmetric in the tags.

Two weaker closure tests also follow.

* It suffices to attach a prefixed copy of the **current** configuration
  to itself, aligning a chosen j path with its own prefix. If one
  column already witnesses W through H^k W, the aligned enlarged
  column witnesses these and H W through H^(k+1) W. Choose that
  column again. This uses only step 3 of the earlier enlargement.
* To exclude a simultaneous bound on both tags we do not even need
  alignment. Suppose we can retain the configuration and its prefix
  in one new configuration by any two common suffixes. Iterating
  this alone produces at least m different entries on (Y,Y) after
  m−1 rounds. There are at most rᵢ rⱼ such entries by the row
  definition and transposition. Hence at least one of the two row
  counts is at least √m. This is exactly the obstruction already
  at step 1 of the enlargement, even with freely chosen joins.

In particular, if a closed term with exactly two fixed classes
exists, its lift has **no** nonempty bounded family with these
operations on any colliding pair, even if the family selects its
own alignments. There must be a collision among the first three
tags. Therefore the assertion that every injective two-class
example admits such a family for at least one pair is equivalent
to nonexistence of a two-class example. Even the assertion that
every such example has some good C012 history is equivalent to
that nonexistence, since every off-axis output of the lift misses
a finite image and cannot be fixed. The same conclusions apply
separately at every finite count above one.

The infinite test in the preceding section has actual collisions
at all pairs and gives an unconditional control. A singleton has
no Y to use, and all histories there give one row. The result does
not rule out a specially chosen **different representation** of
a hypothetical count with better histories. Nor does it concern
rules that discard one copy's comparisons on alignment, which
would not support the previous counting proof. No finite example
or exclusion of a finite count has been obtained.

## Changing the injective representation · approach before proof

13 December 2026 · [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89)
· continuation from 661a640b31c0059148d08b7bdf45bc08f4138081.

Test changing the representation by factoring an iterate in the
opposite order, allowing open β-conversions. The two connecting
terms need not be passive or invertible. Directly putting an observer
around the old bracket fails because the observer can consume its
operator. Instead, after the given join, advance both colors to a
common generation. At that generation only, use a block of unfoldings
and change the factorization **inside** the inherited seed. Place
the protected bracket around the observed call. Check both the mixed
value and the two decorated conversions before resuming ordinary
reduction. Look for a finite image-depth bound. Distinguish this
from maps inducing inverse bijections only on fixed classes.

## An obstruction for other representations

**Ordinary theorem.** Let H be the concrete injective lift of the
earlier theorem on all histories. In this section write R₀,Q₀ for
the C012 decoder and code of a new closed program G. Keep K and
A(t) = ⟨H,t⟩ for the classifier of H and its label input. Use
positive a,b, a nonnegative e, a closed observer P and a two-variable
context C with no other free variables. Suppose

    P(G^b x)     = H^a(P x)                 for a fresh variable x,
    P(C(x,y))    = H^e y                    for fresh distinct x,y,
    C(Z,P Z)     = Z                        for every closed fixed Z of G.

All equalities are pure β. The first two are **open** equations.
The third is required only on fixed classes. Assume P separates the
fixed classes of G. We do not assume a test for fixedness or a
closed inverse to G. The case of interest has exactly two fixed
classes and G injective. The proof below does not need injectivity
of G.

Then at any collision of two different C012 tags for G and any
actual history h, the entry W = Tₕ(U,V) on two fixed inputs outside
the anchor never repeats under G. More precisely, choose m positive
with n = bm−1 at least the number of inherited seed contractions
on each of the two original paths. Then

    P W is outside the image of H^(am+e).

In particular no good history or bounded family with the stated
prefix and retention operations exists there. We now prove this
claim, then describe which changes of representation it covers.

### A single change of syntax at generation n

A bracket around an argument t can be lost if P applies t. We need
the bracket around **P t**. We therefore use a different decorated
system for this proof. As before each decoration uses just one tag
i, and we work with two separate decorations of the common term.
Use depth constants c_d and write

    B(d) = c_d wᵢ R₀ Q₀,        p(z) = λy.y z.

Erase c_d to the seed for i at G. Use ordinary β, transparent
brackets with the same peel rule, and exactly one constant rule
per d. There are **no brackets** in the ordinary constant rule.

    d ≠ n       c_d → λr.p(B(d+1))
    d = n       c_n → λr.p(C(B(n+1), [P B(n+1)])).

All insertions avoid capture. The right sides are closed in the
decorated syntax. Parallel confluence from the preceding proof
applies unchanged, since a constant expands once to a fixed closed
term in its complete development. Newly exposed steps need not
be taken in the same round. The rule at n may copy or discard
either supplied expression through C. Every bracket encloses a
closed expression.

**Important distinction.** The special rule erases to a conversion,
possibly not a forward contraction. It will be used at one prepared
front only. No claim that arbitrary β-paths lift through that rule
is needed.

Start with the two actual paths to the common loop endpoint and
append R₀,Q₀ to read it. Their sources are now B(0) after coloring.
They lift using only ordinary constant rules, since reaching a step
at c_n would require at least n+1 inherited unfoldings. Constants
of the two colors occur at disjoint sites in the ordinary endpoint,
by distinct tags and normal proper subterms of the seeds. Advance
each surviving site to depth n by ordinary constant steps only.
These are real seed steps, each leaving one next constant. No other
steps are needed. This is a common continuation, acting at disjoint
sites and preserving the mixed value. No brackets are present yet.

At **every** such site take the special rule once. To describe this
precisely in the two separate systems, at an i site take the rule
in the i decoration. In the j decoration replace the ordinary
unmarked seed there by the erasure of that same right side. This
is a β-conversion because B(n+1) erases to Sᵢ(G) and

    C(Sᵢ(G),P Sᵢ(G)) = Sᵢ(G).

The seed itself contracts to λr.p(Sᵢ(G)). The conversion in the
other decoration is entirely inside an unmarked closed subterm.
Do the symmetric replacements at j sites. There is no conflict
because these sites were disjoint. We have a common new erasure
and in each decorated calculus a conversion from its own B(0).

In a mixed evaluation substitute λr.p(U) for each i constant and
λr.p(V) for each j constant, erasing brackets. At the special i
step the new B(n+1) evaluates to G U = U, so the right side has
value λr.p(C(U,P U)) = λr.p(U). Likewise for V. Thus the mixed
value still equals W. No test on a nonfixed mixed input to C has
been made.

Now **all** remaining indices exceed n. From now on only ordinary
rules can occur in a forward path. The two protected sets, made up
of all brackets and constants on their respective sides, start
disjoint since new pieces of each color were placed only inside its
own old sites. The preceding disjointness proof applies to all
future common suffixes. In particular the change of erasure at the
special step did not presume confluence of a two-color system.

### Force the observed calls

Apply the ordinary closed P to the common new erasure, with its
two decorations. The mixed value becomes P W. For the i system
there is the following decorated conversion, where the first n
ordinary unfoldings and one special unfolding are taken from B(0).

    P B(0)
      = P(G^(n+1) C(B(n+1), [P B(n+1)]))
      = H^(am) (P(C(B(n+1), [P B(n+1)])))
      = H^(am+e) [P B(n+1)].

Indeed each decoder application on a pack produces one G around
its contents. The second and third lines substitute decorated
terms in the two open equations. They do not use the fixed-input
equation with a decorated argument. The same calculation applies
to j.

Set q = am+e. Expand the displayed q layers of H into the pairs
and literal classifier abstractions from the preceding proof,
following the recursive argument in the right component at
each level. This time there is just one required bracket on the
selected chain, around the **last** observed call. Other copies can
occur elsewhere. No expansion of P inside that bracket is needed.

Both the prepared term and this specified form are convertible
in the single-color calculus to P B(0). Join them by decorated
confluence. As in §2 of the preceding proof first force the i
form, lifting the ordinary suffix on the j side, then force the
j form and lift back. This use of forward suffixes is legitimate
because every remaining index on the prepared sides exceeds n.
The specified forms also contain only indices above n. There is
no further special step, even on the lifted paths. The mixed value
remains P W by ordinary transport. The brackets at the bottom of
the two selected chains survive, since they occupy argument
positions in the label pairs. In particular P cannot consume its
own enclosing bracket.

### Distinguishing the two paths

Use the slot lemma and weight comparison above. At level l from
1 to q the recursive argument in the selected label pair on the
unchanged side represents

    H^(q−l)(P X),

where X is the common class of the two tagged solutions for G.
With only the i change it represents H^(q−l)(P U) on the i side,
and the j change gives H^(q−l)(P V) on the j side. These formulas
follow by evaluating the specified form before its forward path,
then using ordinary transport in the selected payload. The two
changed classes both differ from the unchanged one by the
separation assumption and injectivity of H.

The two distinguished slots must first differ at some l ≤ q.
Otherwise the last observed calls have the same bracket address,
contradicting disjointness. At this first different level use the
weight zero on the K-label of A(H^(q−l)(P X)) and one elsewhere.
It is constant on the list links. The map t ↦ K A(t) is injective
on all closed classes, so the two changes in separate slots each
increase the weight by one. The changed right component is outside
the image of K. At every preceding coincident level, an H-predecessor
must be the next changed input by the same label injectivity.
These are exactly the two cases of §4 above, now without an outer
pack to read. It follows that P W misses the image of H^l, hence
also that of H^q.

If W repeated under G, its forward orbit would be eventually
periodic. The subsequence with step b would also repeat. Applying
P would yield a repetition of P W under H by the first equation.
Injectivity of H would make P W periodic, contradicting the finite
image depth. This proves the claim and the restricted-family
consequence by the prefix argument.

### Which changes are covered?

**Reversing factors.** If G^b x = B(P x) and H^a x = P(B x)
openly, use C(x,y) = B y and e = a. Then P separates the fixed
classes of G by applying B, and the first two required equations
follow by composition. Taking a = b = 1 gives a bijection on fixed
classes in both directions. For larger powers it gives a bijection
between the fixed classes of the indicated iterates, without asserting
that these are all fixed for the single steps. An open β change of
the program itself is covered by P = I and C(x,y) = y with e = 0.

**A new injective lift on top.** For any program J take a representation

    G x = ⟨J(L x), N(x)⟩

openly, with arbitrary N, provided first projection L separates the
fixed classes. Write R₂ for second projection. Take P = L and
C(x,y) = ⟨y,R₂ x⟩. Then P(C(x,y)) = y, and C(Z,P Z) = Z for fixed Z
because every such Z is a pair. This uses no η law on arbitrary
terms. Thus G meets the comparison equations with target J and
a = b = 1, e = 0. In particular we may apply [C010](../research/claims/C010.md)
again with **any** classifier realizing its required partition. The
first component calculation is open by the displayed self-application
in C010. This does not put a restriction on the new classifier's
reduction paths.

**Composition.** For clarity, call the three comparison equations
and separation a comparison from G to H. If we have comparisons
from G to J and from J to H indexed by 1 and 2, and P₁ maps G-fixed
points into J-fixed points, they compose. Take

    P x = P₂(P₁ x),        b = b₁ b₂,        a = a₁ a₂,
    C(x,y) = C₁(x, J^r (C₂(P₁ x,y))).

When P₁ x is J-fixed the extra r steps in the **restoration**
equation do nothing after using the second restoration. For the
open observer equation choose r ≥ 0 with e₁+r a multiple of b₂.
Then

    P(C(x,y)) = H^e y,        e = a₂ ((e₁+r)/b₂) + e₂.

The open equation for the powers follows by iterating the two given
ones. Separation follows successively. Thus the middle program need
not be injective and need not itself have any classifier syntax.

**Existing normal representations.** Starting with the concrete H,
[C003](../research/claims/C003.md) reverses the pack and read factors.
Their equations hold on variables by direct decoding. A further
C010 lift therefore gives a different injective presentation of the
same fixed count, but it still cannot have the bounded family when
there are two classes.

The same applies to the [single doubled binder construction](../research/approaches/A043.md)
followed by C010. Here are the open checks using the **local names
in A043**. They matter because bijections alone do not imply the
comparison equations.

1. In §1 put P y = T(y K,K) (y (K I) I I I). Then the local
   H y = A(P y) and P(A z) = F z openly. Indeed the two selector
   reductions of A use no step in z and the application tree is
   convertible to F. These are reversed factors.
2. In §§2–3 put P x = E(x,x). Then Q x = B(P x) and P(B y) = H y.
   The latter calculation works on a variable y: each round
   B(y) B(y) C supplies B(y), B(y), K, y, and the final K discards
   the unused syntax. Neither the initial unpacking nor these
   rounds requires an application of y to reduce. This checks the
   open law despite the closed-input wording of the contract.
3. For §4 use D,C of that section. With the parameter list V and
   identities as there, D(G x) = Q(D x), D(C y) = Q² y and
   C(D x) = G² x follow by substitution and P(I⃗) →* Q in the
   local notation of §4. For example G² x reduces under its binders
   to λt V.t (P(V) (x P(I⃗) I⃗)). Thus the reversed-square equations
   hold openly. D sends fixed points to fixed points by the first
   identity, and C does so in the reverse direction by G(C y) = C(Q y).

All three steps preserve the single-step fixed classes by the given
identities, so the composition condition applies. This observation
is about the representation of the particular starting H, not a
claim that every normal term of that type is obtained this way.

### An infinite control after another injective lift

For a check with actual collisions in a changed representation, take
G to be the pair lift of H again, this time using any fixed closed
classifier N₀ from C010 independent of the input, and N(t) =
N₀ ⟨G,t⟩ in the pair formula. Use its literal self-application so
that G t reaches the displayed pair without evaluating t. The new
classifier need not be K. Projection L sends G-fixed points to H-fixed
points bijectively. The comparison above applies with a = b = 1.

Repeat the earlier infinite test with two precise changes. The code
generator now constructs q(G) for this composite template starting
at F = C_E. Replace the projection in B₀ and U(t) by L after L.
Thus U(t) = L(L(T(w(t),q(G)))). The same fixed code calculation
still reaches U(t) from E t without evaluating t. Unfolding the
call and projecting the two pairs gives

    U(t) →* L(L(G T(w(t),q(G)))) →* F U(t) → L_E(U(t)).

Neither classifier is evaluated in the two projection steps.
The same bounded comparisons of list ends and competitors thus
give infinitely many fixed classes by A047 §3. The ends now
represent L(L(Sₖ(G))) and L(L(S₀(G))). Both are fixed by F,
so identification by F gives equality. Two successive applications
of uniqueness on fixed lifts make all the Sₖ(G) equal. Here the
obstruction therefore applies to actual collisions of a second
injective representation. This control does not require a second
C012 family in the same syntax.

### A boundary test on the original input

Suppose F itself has two fixed classes and H is our lift of F.
There is a closed section on fixed classes which might suggest a
comparison in the other direction. Put

    J t = ⟨t,w(t)⟩,    w(t) = K A(⟨t,w(t)⟩),

using ordinary recursion with t as a parameter. Then L(J t) = t
and R₂(J t) = K A(J t). For fixed t, J t is fixed by H and unique
over t. Yet for **every** nonfixed t we have

    J(F t) ≠ H(J t).

Otherwise the second components give K A(J(F t)) = K A(J t),
forcing F t = t by injectivity of the label and first projection.
In fact J(F^b t) = H^a(J t) for a,b positive would imply
J(F^b t) = H^(a−1)(J t) by the same second-component argument.
Comparing with H^a(J t) and cancelling H^(a−1) gives H(J t) = J t
and hence F t = t. Nonfixed inputs exist since F has only two
fixed classes and distinct normal forms supply more closed classes.

Thus even the natural mutually inverse maps on the fixed sets do
not by themselves provide this transfer back to F. No assumption
of open equality from closed tests was made. The remaining question
is whether an injective representation outside these comparisons
can carry a bounded family. I have neither constructed one nor
proved impossibility for every representation. These are ordinary
proofs with no new formal verification.

## A bijection on the fixed classes alone · approach before proof

13 December 2026 · [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89)
· follow-up from 89209da9024e7bde2520aca2397d8ca979a73e62.

Keep the very same H on both sides. Inspect the right component of
an actual mixed output even after it has left the image of H on
the way backwards. Try to follow a predecessor using only the
classifier label. Compare with the section J composed with first
projection, which fixes every fixed class. Check arbitrary shifts
on both sides and passage to periodic inputs. Distinguish failure
to transport actual values from the separate existence question
for bounded families on two different programs.

## A fixed-class bijection can lose all the observed row distinctions

**Ordinary result.** Let F be any closed program and H its concrete
pair lift from the theorem above on all histories. Write L,R₂ for
the two projections and

    N t = K A(t),        H t = ⟨F(L t),N t⟩,
    J z = ⟨z,N(J z)⟩,    E t = J(L t).

The recursion defining J is ordinary self-application with parameter
z. The right label N is injective on all closed classes as shown
above. Recall that L induces a bijection on all periodic classes
preserving times, and L(H x) = F(L x) even openly. Also L(J x) = x
openly and J and L are inverse on the fixed classes. In particular

    E(E t) = E t,        E X = X for every H-fixed X.

The following two failures hold for actual C012 histories.

* At any collision of H with a second fixed class, a configuration
  with one partner can have arbitrarily many different rows and
  just **one** row after applying L to every output. Applying E
  instead also leaves one row, although E acts as the identity on
  the fixed classes.
* The image of J cannot meet the forward orbit of **any** off-axis
  replay value of H, even after any number of forward steps from
  the J side. Thus injecting the inputs and outputs of a replay
  table for F via J never gives a replay table for H at the
  corresponding anchor when there is a second class. This holds
  for arbitrary choices of paths, not just those in the first test.

These are failures of transporting actual values and counts by the
given maps. They do not compare existence of bounded families after
unrelated choices of paths. We give both an exact two-class conditional
application and an infinite control below.

### The right labels distinguish rows that first projection forgets

Fix a collision i,j at X for H and another fixed Y. For any positive
m take one common endpoint D of the two loops, with m paths at i and
one at j, giving different values W₁(Y,Y),…,Wₘ(Y,Y). Here Wᵣ denotes
the **whole** inner table of path r against the chosen j path. Such
a configuration follows from prefixing any join and aligning the j
paths as in the preceding results. The same construction works for
any initial array of paths even without this distinctness assumption.

Make a new **outer** join of the same two loops. On each side use the
actual forward reduction for u = i,j

    loop u →* p(⟨F(L Sᵤ), K A(Sᵤ)⟩),

where p(z) = λy.y z and Sᵤ = Sᵤ(H) = (loop u) R₀ Q₀ with R₀,Q₀
now the H decoder and code. This is the path from the one-classifier
lift above, leaving an inherited recursive call in each component.
Crucially the two copies can be reduced independently.

1. In the first component join F(L Sᵢ) and F(L Sⱼ) by confluence.
   Take the **very same** path on the i side for all m rows, and
   just one path on the j side. Denote its changed value by B(U,V).
2. In the right component do **not** run K. Inside its argument
   A(Sᵤ) = ⟨H,Sᵤ⟩ reduce only the loop subterm of Sᵤ using the
   chosen paths to D. The resulting right component is literally
   K A(D R₀ Q₀) on every path.

This gives a single endpoint with one actual j path. After changing
the inherited marks for any fixed U,V its readout in row r is

    Zᵣ(U,V) = H ⟨B(U,V),N(Wᵣ(U,V))⟩.

Indeed the inner loop already has its decoder and code attached, and
the last H comes from reading p. Extra depth at the copied origin
has no effect on fixed inputs. The outer pair, N and H are injective
in the needed positions. Thus **all** distinctions between the inner
tables survive in the new ones. Yet

    L(Zᵣ(U,V)) = F(B(U,V))

is independent of r on the entire domain. The projected row count is
one, also after composing with J. This is an exact equality of tables,
not an inability to decide equality. The original i row count is m.
With a supplied array having many paths of both tags the same proof
uses a single first-component path per tag and keeps all right paths.
Every cell then projects to the very same table, and all original
row and column distinctions survive before projection.

In particular no upper bound depending just on projected row count
can control actual row count, even with this split projection and
the open step equation. In this assertion projection means applying
the map to table values. It is **not** presumed to yield a family
of paths downstairs. Indexing by corresponding fixed inputs via the
bijection does not change the count. Nor can a common number of
additional H steps restore any of these distinctions under L,
since L commutes with the steps.

### In the reverse direction entire components are missed

For a closed class t define a partial predecessor ρ(t) by

    ρ(t) = u    iff    R₂ t = N u.

This is single-valued by injectivity of N. It is an external relation
on β-classes, not a proposed λ-term or a decision test. A first
component mismatch does not prevent this predecessor. In particular

    ρ(H t) = t,         ρ(J z) = J z.

Every J z has an infinite chain. Applying any number of H steps to it
preserves that property.

In contrast let W be **any** off-axis output Tₕ(U,V) of H, with
both inputs different from the anchor. The first split in §4 of
the all-histories proof gives

    W = H Z₁,       R₂ Zₗ = N Zₗ₊₁   for l < d,
    R₂ Z_d outside the image of K.

Thus the chain from W ends after exactly d steps, as the image of
N is contained in that of K. The split index is independent of the
particular forced comparison used to calculate it, by uniqueness
of ρ. Prefixing W by k steps adds k to the length. Consequently

    H^k W ≠ H^l(J z)       for all closed z and all k,l ≥ 0.

This argument needs the right-component conclusion at the split.
Finite H-image depth alone would not suffice. For instance J z with
z not fixed by F lies outside the image of H, since H t = J z would
force t = J z by ρ and then F z = z. Its ρ-chain is nevertheless
infinite.

This separates E W from W, and indeed from **every** off-axis
entry of **every** H history, even allowing unequal prefix lengths.
The identity and E therefore induce the exact same bijection on
fixed classes but have incompatible effects on the replay values.
Even the map J from the other program, injective on all classes
with a closed left inverse, lands wholly on the wrong side of this
test. For example if F has a history with another fixed input,
applying J to that table's off-axis entry cannot give an off-axis
entry of H. This holds whether that F entry is fixed, periodic or
nonrepeating.

### Application with two fixed classes

If an injective two-class F exists, use precisely this F and its H.
Both are injective two-class programs. Both have a collision among
three tags. Take the anchor X of any H collision and the other
class Y. The only entry needing comparison is (Y,Y). The m rows
above differ already there and become identical under E, a closed
endomap of this **same** program's class set inducing the identity
on the two fixed points. In the other direction J misses every
off-axis replay component. There is no need to assume either program
has a bounded family. The fixed-class inverse equations cannot by
themselves justify matching the rows or transporting a witness
table, even conditionally at that count.

### An unconditional test with the same colliding indices on both sides

Here is a pair of injective programs with infinitely many fixed
classes, both with tags 0 and 1 colliding, and those collisions at
corresponding anchors. This tests both directions without assuming
any solution of the finite problem.

Use [A048 §1](../research/approaches/A048.md#1-which-classifiers-have-infinitely-many-fixed-classes)
with Scott indices t₀ = λz f.z, s = λn z f.f n, d = λt.t₀ and
tₖ₊₁ = s tₖ. In this construction call the list generator D and
the classifier F = C_D. As always H = H(F) is the literal lift.
Make D tₖ return the following programs.

| k | program |
|---|---|
| 0 | S₀(F) |
| 1 | S₁(F) |
| 2 | L S₀(H) |
| 3 | L S₁(H) |
| ≥ 4 | S₀(F) |

For precision on self-reference, use the same program templates as
in the earlier infinite control. On input a code of B, two closed
generators produce the normal compiled trees of C_(B ⟦B⟧) and
H(C_(B ⟦B⟧)), respectively. This is a fixed syntax calculation on
the supplied numeral. Form B₀ = λb t.case(t,b) where case performs
at most four Scott inspections returning the indicated template
with literal tag 0 or 1 and the appropriate tree generator on b.
Use T(u,Q) from [A047 §4](../research/approaches/A047.md#4-make-the-entire-padded-sequence-agree)
for each S, and L for the last two projections. More explicitly at
inspection r = 0,1,2,3 apply the remaining index to the corresponding
zero branch and a lambda on the predecessor which proceeds to r+1.
At r = 4 ignore the remainder and return the first template.
With D = B₀ ⟦B₀⟧ the generated trees are exactly those required.
This is finite because forming a template does not evaluate the
code generator at the code of B₀.

Every D tₖ and D (d tₖ) therefore reduces in uniformly bounded
cost to one of the four literal programs in the table. In particular
a Scott successor exposes its predecessor without reducing it, and
d discards its argument. The two code calculations on the one fixed
numeral have fixed finite costs. The finite-competitor criterion
of A048 gives infinitely many fixed classes of F.

All four programs are fixed for F by tagged fixedness and projection.
Every partner gives S₀(F), so realization followed by fixedness
makes all four equal. The F classifier is therefore injective by
[C021](../research/claims/C021.md), since every link is already
a β equality. By uniqueness of fixed lifts, S₀(H) and S₁(H) agree
and J maps the F anchor to the H anchor. The constructions above
now apply to the same tag pair in both programs. This supplies an
unconditional example of the two transport failures, not a finite
counterexample or a pair of programs known to differ in existence
of bounded families.

### The precise remaining implication

For the injective two-class question let Bad(G) mean that **no**
colliding pair of G supports a nonempty family with bounded rows
on both tags, closed under the previous prefix and alignment
requirements. Distinguish these two assertions.

1. Bad transfers between injective two-class programs related by
   closed maps inverse on their fixed classes.
2. Bad holds for every injective two-class program.

They are equivalent. In 1 it even suffices to require transfer from
the particular lift H(F) to F by L with section J. Indeed H(F)
always has Bad by the all-histories theorem and has the same count.
This gives 2. Conversely 2 immediately gives 1. The same argument
works for the weaker retention condition that keeps a configuration
and its prefix together without requesting alignment.

Thus one can rule out the direct transports of values and row counts
while the bare implication about existence of **some** other bounded
family is still open. Proving that implication even just along these
split projections would already prove the universal obstruction.
Disproving it would exhibit an injective two-class program with a
bounded family, hence in particular realize the count two. Neither
is established here.

## The split projection on whole families · approach before proof

13 December 2026 · [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89)
· follow-up from a2c21e676aec5c8a2218aaa12e8ebe4aea466411.

Do not lift a finished table by applying the section to its outputs.
Instead describe a configuration by one colored expression. At a
shared site store the set of paths having that mark. Erasing paths
should preserve conversion, and a compatible expression should
be realizable by genuine paths using confluence. Test substitution
of formal fixed points into these expressions. For matching anchors,
try to lift a whole F family by choosing the left component from
F and an independent right component from H. Check the reverse
projection, copies, prefixing and one-path alignments. Keep projected
bounds separate from ordinary bounds.

## Which bounded families are visible under the split projection?

**Ordinary theorem, with a matching-anchor hypothesis.** Take any
closed F and the concrete pair lift H. Use fixed classes X of F
and X′ of H with L X′ = X, so J X = X′. Choose at least two distinct
colliding tags at X for F, and as many distinct colliding tags at X′
for H. Identify the two lists by any bijection. No equality of the
literal seeds or their indices is required.

On H configurations count **projected rows** by applying L to each
table value, using J on the fixed inputs to name them by F classes.
Use exactly the old row definition after this operation.

* F has a nonempty family with bounded ordinary rows if and only
  if H has a nonempty family with bounded **projected** rows.
  One can keep all the same bounds, separately for every tag.
* On both sides require prefixing and the ability to join two
  configurations with a prescribed single partner aligned, with
  freely chosen suffixes, retaining both lists of paths. Ordinary
  joining without alignment can be included. The result also
  works if only prefixing and ordinary joining are required.
* In fact every finite table array for F is a projected array for
  H and conversely. The family claim is stronger. Individual
  realizations of arrays alone would not justify closing a family
  under the operations.

The proof uses the same H that has **no** family with bounded
ordinary rows at such tags when there is a second class. Thus the
obstruction relevant to F is the projected one. The all-histories
proof of ordinary growth upstairs does not automatically give it.

### Recording overlap exactly

Use G for either program, Z for its anchor, and R,Q for its decoder
and literal code. A path name designates one path of one tag.
Keep a finite nonempty list of names per tag. Names are distinct
even when two paths agree. At each marked site record the nonempty
set D of names whose marks occupy that site. D has just one tag
because different seeds never overlap. In particular repeated
uses of a tag need not have disjoint markings.

A **description** is a finite term with a constant x_D for every
allowed set D, using only variables bound in the term. In addition
to β allow conversion generated by

    x_D → G x_D.

When retaining only some names, replace x_D by x for the intersection
of D with the retained names, using its new subscript, or by Z if
the intersection is empty. These restrictions preserve conversion
because G Z = Z. Use the same representative of Z throughout, up
to β. A description is admissible when restricting to any one
name a gives x_{a}, where a singleton subscript means the singleton
set. Its entry for two names of different tags is obtained by
giving constants containing the first name the first fixed input,
constants containing the second the second fixed input, and all
others Z, then applying G **once**. This respects conversion on
fixed inputs. The last G accounts for reading the outside pack.
Prefixing a description M gives G M.

There is no extensionality principle here. Conversion of descriptions
is ordinary finite rewriting with these extra formal constants.
Interpretation in the closed calculus is only used at fixed inputs
or when an explicit calculation justifies it.

### Exact realization by paths

We prove that the descriptions up to conversion represent the
configurations needed here, including their joint extensions.
For a subscript D of tag i another presentation uses a seed constant
c_D with rule

    c_D → λr.p(c_D wᵢ R Q),            p(t) = λy.y t.

Its erasure is the literal seed of i. In this presentation an empty
intersection of names restores the literal seed.
Parallel development as in the one-color argument proves confluence
in both presentations. Expand each source constant once, independently
of its name. The right sides are closed. The translations are

    x_D ↦ c_D wᵢ R Q,                 c_D ↦ λr.p(x_D).

They respect both systems' equations and are inverse up to conversion.
For the composite on x use p(x_D) R Q = G x_D = x_D. For the
composite on c use its own expansion. They commute with restriction
up to conversion because the erased call represents Z and the
literal seed converts to λr.p(Z). One may replace Z by any fixed
representative of its class in this assertion.

Any ordinary common loop endpoint for at least two tags has shape
p(M). Before its outer tag is consumed a loop is an application with
that unchanged normal last tag. Once it is consumed the term is a
pack, since the only first seed step exposes λr.p of the recursive
call and the head variable of p stays bound. Distinct normal tags
cannot agree at two early stops. Replace the marked sites of the
endpoint by their c_D and translate the body to the x presentation.
A seed cannot straddle the pack binder or its variable head. Keeping
one name gives the colored path from c_{a} wᵢ, which converts to
p(x_{a}) in translation. Stripping p is valid by confluence and
the rigid bound head. Thus the body description is admissible.
The entry calculation above gives exactly the original table.
A common suffix preserves the description up to conversion by
transport of the site labels. The prefix operation puts a pack
around the old endpoint applied to R,Q, giving G M as claimed.

Conversely start with an admissible M and take p of its translation
in the c syntax. It has a common ordinary erasure. For each name,
the corresponding one-name restriction is convertible to its colored
source loop. By confluence make the restriction a forward reduct
of that loop, extending the current term as needed. More precisely,
a forward path on a restriction lifts to the full c syntax. At an
erased site the literal seed has normal halves so its only internal
step is its unfolding, simulated by the full constant rule. Outside
such sites, ordinary β-steps and kept constant steps lift directly.
There is no crossing with an erased binder since a seed is an
application. The restriction after each lifted step is exactly the
chosen reduct, as the constant rule erases to one seed step.
Apply this procedure to the finitely many names successively. An
earlier forward-reduct property persists under subsequent suffixes.
Erasing gives actual paths to one endpoint with the required
markings, and the translated body has remained convertible to M.

The same argument realizes **extensions of given configurations**.
Take two actual configurations with separate path names. Suppose
a proposed joint description restricts, up to conversion, to the
description of each. In the preceding construction use both entire
lists in place of single names and start the two joining paths at
their already colored endpoints. This gives a common ordinary
suffix shared by every member of a list. If two
designated names of the same tag must align, require that each D
in the proposed term contains both or neither of them. This
condition persists on the full forward path because a constant
step retains its subscript and substitutions only copy or discard
constants. The two designated paths finish with identical markings.
The converse follows by recording the actual joint endpoint.
This proves that we may work with admissible descriptions modulo
conversion, including compatibility with these specific operations.
It does not require deciding which descriptions are convertible.

### Two substitutions and a free choice of right component

Write x_D for an F constant and y_D for an H constant. Write u
for the substitution from F descriptions to H descriptions and v
for the opposite substitution, both leaving ordinary syntax unchanged. Set

    u(x_D) = L y_D,              v(y_D) = J x_D.

Indeed F(L y_D) = L(H y_D) = L y_D. Also H(J x_D) =
⟨F x_D,N(J x_D)⟩ = J x_D, using the section's own defining
equation. Thus both substitutions preserve conversion. The matching
anchors ensure they commute with restrictions, even if an entire
subscript disappears. They preserve the condition of containing
two designated names together. We have v(u(M)) = M by L J.
We do **not** set J(L y_D) equal to y_D.

Send an admissible H description B downstairs by

    down(B) = L v(B).

This is admissible since on one name it gives L(J x_{a}) = x_{a}.
It respects restrictions and down(H B) = F down(B). Its ordinary
table is exactly the projected table of B, by substituting the fixed
inputs and using L H = F L. In particular any family upstairs
projects to a family downstairs after passing through descriptions.

The lift of a description M downstairs needs an independent
admissible H description B on the same names. For existence,
take ordinary paths at the chosen colliding H tags, repeating paths
as necessary. Form

    pair(M,B) = ⟨u(M), R₂ B⟩.

Its one-name restriction gives ⟨L y_{a},R₂ y_{a}⟩ = y_{a} since
y_{a} = H y_{a} is a pair up to conversion. This only uses pair
reconstruction at a formal H-fixed argument. We have

    down(pair(M,B)) = M.

Thus the array lifts exactly after projection. The formula does
not assert any independence of the actual row values before
projection.

### Passing the closure requirements in both directions

One can take as a family of actual configurations all realizations
of the selected description classes. The extension result above
ensures that a joint description suffices to extend any chosen
realizations. Conversely, descriptions of a family of actual
configurations have the required extensions by choosing representatives
in that family. Path names can always be renamed and fresh copies
used. Only one suitable extension must be available for each
request. The family can choose its own suffixes.

* Downwards take the images under down. Given two such descriptions
  choose preimages in the H family, extend them there with the
  requested alignment, and apply down to the result. The restriction,
  prefix, and table calculations prove all requirements.
* Upwards take every pair(M,B) with M in the F family and B any
  admissible H description on its names. For prefixing, H applied
  to the pair has first component F u(M) = u(F M), since u
  leaves ordinary syntax unchanged. Its right component can be
  taken from the admissible description H(pair(M,B)) itself.
  Hence the prefix remains in the family.
* For a joint extension choose the required extension of the M's
  downstairs. Separately extend the B's upstairs. This is possible
  for arbitrary B's by realization and one-color confluence. In
  both extensions use the same names and align the same designated
  two paths. If the downstairs join added names, duplicate paths
  of the appropriate tags in the upstairs join to supply them.
  Other marks may overlap differently in the two components. The pair of the resulting
  descriptions has both requested restrictions and retains the
  required alignment. The extension proof now gives the actual
  common suffixes for the original configurations. Ordinary joining
  is the same argument without a designated alignment.

Consequently every uniform bound passes in both directions for
the indicated choice of ordinary versus projected rows. In the
injective two-class case all these comparisons reduce to the one
off-axis input pair, but the construction used no such simplification.

### What the proof requires of the anchors

For any program G and any fixed class Z one may define the formal
description problem with erasure to Z even if no tag gives Z.
The algebraic calculations do not equate different anchors. In
particular a substitution sending a disappearing y_D to J x_D
requires J X = X′. A bijection of fixed classes alone does not
identify the classes of the two **chosen tag families**.

At matching anchors we have a further exact consequence. For fixed
G and Z the possible arrays and the family problem depend on the
number of distinct tags alone. The
description equations do not mention those indices. Renaming is
enough before realization. This does not make a new tag at a class
where none is known. The four-branch infinite example above meets
the matching assumption with tags 0 and 1 on both sides.

Finally, suppose both programs are injective with exactly two
fixed classes and the anchors match. The desired transfer at these
anchors is now equivalent to ruling out an H family with bounded
**projected** rows. We know the ordinary rows grow, and individual
arrays can lose all distinctions on projection. The point of this
theorem is that even a coherent choice of projected arrays has
an exact downstairs meaning. It still does not prove that every
such choice must grow. We next isolate a necessary dynamical
condition on the projected entries.

### Periods in the projected array

Use two tags and allow the specified single alignment at **either**
tag. Suppose F is injective and there are exactly two fixed classes.
Consider a bounded family downstairs or a family with bounded
projected rows upstairs. Let r,s be the two **attained maxima**
of the counts in question, and put g = gcd(r,s). Let V consist of
all the values at the unique off-axis input across the family,
taking first projection in the H case.

**Necessary condition.** The nonempty set V is finite and F permutes
it. If the distinct orbits in V have sizes p₁,…,pₗ, then

    g = k₁ p₁ + ⋯ + kₗ pₗ                 with all kᵢ positive integers.

In particular |V| ≤ g. If r and s are coprime then there is only
one value, it is fixed, and r = s = 1. If the family avoids fixed
entries altogether, it requires proper cycles of F of length at
most g. An arbitrary pair of upper bounds cannot replace the maxima
in this divisibility statement.

**Proof.** The argument also works directly on projected arrays
without a downstairs collision. Projection commutes with prefixing
and the two fixed inputs are named via J. Thus at either level a
cell is determined by one value, prefixing applies F to it, and
alignment is available before comparing rows.

Join configurations attaining the two maxima to attain both at
once. Keep this maximal configuration A. Joining it with any other
member cannot split or add a row or column, because each earlier
distinction retains a witness. Hence every value appears in A.
Prefixing gives F(V) contained in V, so finiteness and injectivity
give a permutation.

Apply the copy and alignment argument of the finite enlargement
above to A. In a join of two copies, both copies exhaust the new
row and column sets. Identifying these sets via the first copy,
the second copy acts by permutations preserving the matrix.
Prescribing one alignment makes these symmetries transitive on
rows and separately on columns. Joining with a prefixed copy yields
permutations carrying every value to its F image. Here injectivity
preserves distinctions within the prefixed copy. No simultaneous
alignment of two paths was used.

For v in V let aᵥ count its occurrences in any one row, and bᵥ
in any one column, in the r by s matrix of distinct rows and
columns. Transitivity makes these positive counts independent of
the row and column. The prefix permutations make them constant
along each orbit. Counting all occurrences gives r aᵥ = s bᵥ.
Thus aᵥ = (s/g) kᵥ and bᵥ = (r/g) kᵥ with a positive integer kᵥ.
Summing aᵥ over V gives s and proves the formula. If V is a
singleton all rows and columns agree by the two-class hypothesis.

### What happens over each projected value

In any such projected H family, let v have period p and choose
one history giving v, with actual value W. Prefix the entire
configuration by 0,p,2p,…,(m−1)p steps. Join these copies in
succession, aligning the chosen path of the second tag with its
retained continuation. A single partner now witnesses m actual
values over v,

    W, H^p W, …, H^((m−1)p) W.

They have distinct finite predecessor lengths under ρ by the
all-histories theorem. One can make the same construction at the
other tag and for every v, retaining all these finite tests in
one configuration by further joins. Thus the ordinary growth
can occur over **every** projected value separately. The different
actual rows tested against one partner need not agree after
projection against all the other partners.

There is a stronger version for the family constructed by pair
above. Over any particular downstairs configuration we can repeat
each path m times with **identical projected rows** within each
group. To see this, allow duplication of paths in the downstairs
family. This preserves the bounds and all operations. For a join
first join the originals with the indicated alignment, then
duplicate their continuations. Prefixing commutes with duplication.
Choose the free H description B on the enlarged lists so that for
one group at the first tag its m copies face one partner with
distinct actual entries of B. This uses the earlier prefix and
alignment construction at H, filling any unused names by duplication.
For the lifted description the actual readout of a cell is

    H ⟨M evaluated at the F inputs, R₂(B evaluated at the H inputs)⟩.

Here M and B are evaluated **before** their outside readouts.
The distinct entries needed from B must remain distinct under
right projection at this stage. Choose the m copies starting with
at least one prefix. Then B evaluated in those cells has the form
H^j Z for consecutive positive j and one initial body value Z.
Its right components are N(H^(j−1) Z), distinct by injectivity
of N and nonrepetition of H Z. Injectivity of H proves the claim.
Either tag and any selected group can be used. This supplies
arbitrarily large groups of genuinely different rows with the
same projected row throughout the array, within one family closed
under the required operations.

**Limit and next question.** The family equivalence and the period
formula are ordinary proofs. They do not exclude a constant fixed
entry or a finite collection of proper cycles. In particular we
have neither a proof of Bad(F) nor a two-class counterexample.
Can the formal one-name restrictions rule out a bounded collection
of compatible F descriptions with these finite orbit matrices?
The proof using right labels supplies no growth estimate after L.

## Forcing projected rows · approach before proof

13 December 2026 · [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89)
· follow-up from 719f9528f3a6a0fa91f1aacab022f93aeebefe26.

At a matching anchor use the exact description result. Try to put
independent two-name descriptions at the nodes of a binary tree.
On keeping one name the inner terms must become formal fixed points,
but on keeping two they need not be fixed. Test a depth cutoff on
the branches above each pair so that the other input disappears
and the result is an actual iterate. Use many names of the same
two tags. Compare the full collection with families free to choose
their own joins. In the bounded case check the remaining two
possible fixed tables against repetition and identification of names.

## A dichotomy for all projected histories at one matching pair

**Ordinary theorem.** Suppose F is injective with exactly two fixed
classes X,Y. Take a colliding pair of F tags at X and a colliding
pair of H tags at J X. In the H arrays use projected values as in
the previous theorem. In the F arrays use ordinary values. Only the
input (Y,Y) needs to be tested, named by J upstairs.

For the full collection of histories at the selected tags, exactly
one alternative holds.

1. Every cell of every array has the same off-axis value. This value
   is X or Y and every configuration has one row per tag.
2. For every positive m a single array contains m different rows
   and m different columns.

In particular it suffices to find **two** different values, even
in unrelated histories. This includes two different fixed values
or one value moved by F. There is no need to find a nonrepeating
orbit. We also obtain an obstruction to retaining certain joins in
a restricted bounded family. We do **not** assume that all choices
of common suffixes belong to such a family.

### The two-input term used to join copies

Work first downstairs. Fix a history giving value q. For every
sufficiently large d we can choose an ordinary term C with two
arguments such that

    C(z,X) = F^d z = C(X,z)       with z free,
    C(Y,Y) = q.

The same d works on both axes. To see the open assertion, follow
the two actual paths to their common endpoint. At a mark on the
first path with h previous unfoldings, put

    λr.p(F^(n−h) z)

and at a second-path mark use the other free variable in place of
z. Choose n above every depth reached on either finite path. Read
the changed endpoint by applying R,Q. On filling the second input
by X the second marks convert to their original seeds since X is
fixed and each such seed converts to λr.p(X). First-path tracking
now works with free z. One unfolding at depth h is simulated by

    λr.p((λr.p(F^(n−h−1) z)) wᵢ R Q) = λr.p(F^(n−h) z).

The other steps transport substitution, renaming binders away from
z. At the source loop the changed seed consumes its unused tag
argument and reading the pack gives F^(n+1) z. This proves the
first equation with d = n+1. The other path proves the second.
At Y,Y the depths disappear by fixedness, giving the actual q.
This is the open version of the finite calculation behind
[C012](../research/claims/C012.md), proved here so that a whole
description can be substituted in place of the test variable.

### A choice of common suffixes with constant cross entries

Take descriptions M,N of two configurations with disjoint names.
Use the new description

    C(M,N).

On erasing all names of N its body becomes X by admissibility
and erasure of its last name. Thus the restriction of C(M,N) is
F^d M. The other restriction is F^d N. On any one name this gives
the formal fixed constant as required. By the extension proof these
are genuine common suffixes of the two **d-fold prefixed** lists,
retaining all paths. In each old block the new entries are the old
entries acted on by F^d. In either cross block the retained names
come one from each list. Each argument then evaluates to Y by
its one-name equation. So every cross entry is

    F q.

The old readout is the new body. In detail, C already applies
R,Q to the old marked endpoint, so C(Y,Y) is q. Reading the new
pack p(C(M,N)) contributes one more F. This matters when q is
periodic and moved by F. This join makes no alignment demand.

The same choice is possible directly on **any** two H configurations.
For H descriptions B,D use the ordinary two-argument term C′ from
an H history at the chosen H tags. Choose that history with projected
entry q by the preceding family comparison, and take d sufficiently
large for both C and C′. Then C′(B,D) restricts to the required H
prefixes, and its cross entries project to F q by L H = F L.
In fact only C′ is needed for this direction. No relationship
between the original right components is required.

### Amplification from any prescribed configuration

The collection of entries is nonempty and closed under F by
prefixing. If it is a singleton, its member must be fixed.
Suppose instead it contains two or more values. The following
stronger form holds for either side of the comparison.

Choose **any** configuration A and a cell of value a in it.
For every m and all sufficiently large n, the n-fold prefix of A
has m common suffixes to one ordinary endpoint. Each suffix is
applied to its entire copy of the list. Index the selected first
path and selected second path by their copies. The resulting
square on these indices has diagonal F^n a. Every entry off that
diagonal differs from F^n a. In particular, the two paths used to
start the construction can be fixed before m is specified.

Choose an available q and a depth d large enough for the previous
join, with

    F^(td) a ≠ F q       for every positive t.

If a never repeats take q = a and d ≥ 2. Otherwise a is periodic by
injectivity. Choose q with F q ≠ a, possible by injectivity on the
two available values, and take d divisible by the period of a.

Start with the entire description of A. Use the preceding join
on two fresh copies of the current description, repeatedly. After
k rounds each of the 2^k original lists restricts to its kd-fold
prefix. The diagonal of the selected square is F^(kd) a. Every
other entry is

    F^(ld+1) q        for some 0 ≤ l < k,

since it first crossed between two copies at a join and then went
through l further joins. It cannot equal the diagonal, by cancelling
ld steps and taking t = k−l. Each row and each column is therefore
distinguished by a diagonal test. If a and q are both periodic we
can choose d a multiple of both periods, in which case the square
has constant diagonal a and constant off-diagonal F q.

Choose 2^k ≥ m. For n ≥ kd prefix the whole description by n−kd
more steps, preserving every distinction by injectivity. Apply
the extension proof to the original n-fold prefixed lists. It
works for any finite number of lists by taking them one at a time.
It gives actual suffixes from the **same** prefixed starting point,
since the copies may use exactly the same original paths. Retain
any m copies. In the H case the computation is after projection,
so cancellation uses F. The restrictions themselves are prefixes
in the H calculus before projection.

Even a prescribed further ordinary reduct of the prefixed starting
point can be used as the point where the suffixes begin. First take
the same path to that reduct in every copy. The description of each
copy is unchanged up to conversion, so the very same extension
argument applies. This statement prescribes a finite initial path,
without prescribing the final endpoint.

Consequently, if two values exist, for each m there is an endpoint
at which **every** further reduct admits m rows and columns when
all paths are counted. Just carry the constructed array through
each further reduction. From any other common endpoint one can
reach such an endpoint by ordinary confluence. Thus even choosing
a set of endpoints reachable above every common endpoint cannot
bound the counts if all paths to the chosen endpoints are allowed.
Selecting only some paths is a different restriction.

The proof in either calculus only needs the collision in that
calculus. Matching anchors allow us to use a pair of witnesses
found on either side, including one on each side, by the earlier
comparison. The two-class hypothesis makes one value determine
the **whole** table. On a larger fixed set, two distinct values
at this same repeated input still suffice for growth.

### An equivalent test with open equations downstairs

In the constant alternative write b for the unique value. Then
**every** closed binary term P satisfying the two open equations

    P(z,X) = F^i z,        P(X,z) = F^j z

for some nonnegative i,j has P(Y,Y) = b. Indeed use P on two
distinct formal constants as a description. Both one-name
restrictions hold since the remaining formal constant is fixed.
Its actual entry is F(P(Y,Y)), which must be b. Now cancel F
using fixedness of b. Conversely every actual history supplies
such a term by the open calculation above, giving its value
without the extra F. In particular it suffices to test equal
positive exponents, even arbitrarily late ones. This equivalence
uses open equations. A test on all closed substitutions alone
has not been shown sufficient.

### What a bounded family must avoid

Return to freely chosen single alignments at either tag. Suppose
a family has bounded counts and uses more than one value. Let A
be any member attaining both row maxima. The symmetry argument
for the period formula proves that **every** row and **every**
column of its matrix contains all values in the family.

In any permitted join of two maximal members, including their
prefixes, each copy still exhausts the resulting rows and columns.
Indeed prior distinctions persist, prefixing is injective on
entries, and the two maxima cannot be exceeded. Hence either
cross block, on distinct rows and columns, is the full maximal
matrix up to permutations. Even if one fixes just **one** path
on the first side, its tests against the opposite tag of the other
copy must contain **every** value. A constant row there is enough
to disprove membership of this join in the family. This reasoning
also applies if the allowed join retains additional paths.

There are actual joins violating this requirement for any two
maximal members after sufficiently many common prefixes. The
construction above supplies them even with q chosen from the
family. Thus a bounded family using several values must exclude
all these choices. If the family instead uses a single fixed
value a, then any available q with F q ≠ a supplies excluded
joins in exactly the same way. If a family admits the displayed
joins with **every** available q on sufficiently prefixed copies
of a maximal member, boundedness forces the first alternative
of the theorem for the entire collection.

This last closure condition is stronger than the requested free
choice of suffixes. The existence of an excluded join need not
make a required alignment impossible. In particular the two lists
in our construction use separate names in separate arguments.
The proof does not give an aligned partner across the copies.

### Checks and remaining cases

The one-class control has only one possible table. In the earlier
four-branch infinite control, the F classifier has the nonrepeating
mixed test from the list construction. Use level 1 of the literal
collision proof with k = 1. The two unmarked ends reduce to S₁(F)
and S₀(F), all list ends represent X, and no padding step is needed.
Thus the two-letter argument puts the inner value outside the image
of F. The projected H test follows by the matching-anchor result.
The abstract binary-string control above had two values but a
bound at any fixed pair of tags. That model did not require the
common suffixes just constructed.

For exactly two classes the constant alternative would mean
that on the fixed pair **every** actual history gives the same
binary operation, either exclusive-or or inclusive-or with X as
zero. We have no proof excluding either operation. Even exclusion
of both would force growth for all histories taken together and
would still leave open a bounded family which can choose its own
joins. Can one rule out a family which admits the necessary
alignments but excludes every join with a constant cross row
between maximal copies when its matrix is nonconstant?

## XOR and OR · approach before proof

13 December 2026 · [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89)
· follow-up from 2950dc7516475dfee4d3e278dd4fc701c65f01ec.

Test the universal table by feeding the same formal fixed point
to both inputs and by holding the second input at Y. Compare the
resulting unary maps at the two closed points with their action
in the calculus with a formal fixed constant. Check whether
erasure at the collision anchor can hide an essential argument.
Keep equality at the two fixed classes separate from formal
conversion. Test the consequences of any gap by iteration and
by changing the fixed input to a complete orbit.

## Constant on the fixed classes, essential on a formal input

**Ordinary necessary conditions.** Keep the injective two-class
hypothesis and the matching anchors. Work downstairs at the
collision anchor X, represented by a literal C012 solution with a
normal tag. An arbitrary fixed point need not have such a tag. Under
universal constancy let b be the common off-axis value. Choose any
closed binary P with the open equations

    P(t,X) = F^d t = P(X,t)

for a positive d. Such a P exists by the preceding construction.
We use X as zero and Y as one.

* **XOR**, b = X. The diagonal h(t) = P(t,t) sends both fixed
  classes to X. For every n the open h(F^n z) still needs z.
  The map t ↦ P(t,Y) interchanges X and Y.
* **OR**, b = Y. Both h₁(t) = P(t,Y) and h₂(t) = P(Y,t) send
  both fixed classes to Y. At least one of these maps still needs
  z in hᵢ(F^n z) for **every** n, with one choice of i for all n.
  If either map loses z at some depth then no closed map can
  interchange X and Y. The erasure transfer also excludes normal
  tags for Y. The separate closed-range argument below treats
  arbitrary closed tags.

Here an open term needs z if no reduct omits z. Equivalently it
is not convertible to any term without z, by confluence. For the
chosen h in either case we will get arbitrary numbers of separate
essential inputs at b. We also describe what is lost when testing
only closed substitutions.

### Erasing a variable and cutting the tagged recursion

Use x as a formal constant with x → F x, as in the description
calculus. For closed h the following are equivalent.

1. h(x) converts in this calculus to an ordinary closed term.
2. For some n, h(F^n z) has an ordinary reduct without the free
   variable z.
3. For every sufficiently large n it has such a reduct.

For 1 implies 2, confluence gives a finite path from h(x) to an
x-free term. Track each copy of x by the number j of its previous
expansions. Fill that copy by F^(n−j) z with n larger than all
depths used. An expansion becomes an equality of terms, and all
β-steps are preserved. The final term has no z. For 2 implies 3
substitute further iterates for z. For 2 implies 1 substitute x
and use F^n x = x. If h(X) = b, any closed result in 1 represents
b, by interpreting x as X. In particular, 1 says more than
agreement on the two ordinary fixed classes.

A second fact concerns an arbitrary term T(z,u), with the displayed
free variables distinct. If T(z,X) has a reduct without z, then
for some k the open term T(z,F^k v) has a reduct without z, for
fresh v. Here X must have a representative with a normal tag.
Use the supplied tagged representative of the collision anchor.
Confluence still gives an erasing path. Mark the supplied seed
in each copy of the tagged call, lifting the path as in the
one-color argument. On translating the seed to λr.p(x), the
supplied call becomes F x = x. The resulting expression has
lost z, though formal x's can remain. Use confluence in the
formal calculus to get a forward reduction of T(z,x) to a term
without z. Cut at k as above. Surviving formal constants are
filled by iterates on v, which introduces no z.

Consequently any closed U with predecessors of every finite
depth may replace X in this erasure test. For the chosen k take
U = F^k V and substitute V for v. In particular the transfer
works to Y. The proof works from **any** solution with a normal
C012 tag as starting class, even if it has just one such tag. It
also works with further unchanged free parameters.

### The two proofs

In the XOR case the closed table gives h(X) = h(Y) = X.
Suppose h(F^n z) can lose z. Lift the erasing reduction along
the identification of distinct free variables u,v with z.
Identification of variables cannot create a β-redex. Each
contraction lifts with the same position, using fresh binders.
Thus P(F^n u,F^n v) has a reduct free of both u and v.
But setting v to X gives F^(n+d) u. Substitution of X and Y
for u gives different classes, a contradiction. This diagonal
argument needs no taggedness of Y.

In the OR case the table gives h₁(X) = h₁(Y) = h₂(X) = h₂(Y) = Y.
If each side can lose z, take a common sufficiently large n.
The term P(F^n u,F^n v) then gives an open constant Y on setting
either u or v to Y. By the open perpendicular argument of
[C005](../research/claims/C005.md) it is constant on all closed
pairs. Evaluation at X,X contradicts this. Hence the required
choice of h exists.

For the stronger consequence suppose, after transposition if
necessary, P(F^n z,Y) can lose z. It cannot lose z with X in
place of Y, because F^(n+d) z distinguishes X and Y. This already
rules out a normal tag for Y by applying the second erasure fact
with Y as starting class and X as the replacement. This is a
separate use of erasure, independent of the no-swap consequence.
More generally take any closed g with g(X) = Y. Then

    T(z,u) = P(F^n z,g(u))

loses z at u = X. Therefore it loses z at every U with predecessors
of every depth. In particular g(U) cannot be X, proving the
assertion about an interchange. If any closed map does interchange
the two classes, **both** orientations in the OR case retain their
variable at every depth. In the XOR case such a map is supplied by
the table. It also transfers arbitrary erasure tests in the
reverse direction between Y and X by precomposition.

The use of all predecessor depths is important here. We have
not shown that the value of P(F^n z,g(U)) is Y for general U.
Only independence from z follows from the argument.

### A free tag and the closed range

There is a more direct test than constructing a separate complete
orbit. Let S(t) be the C012 solution with its tag replaced by t,
with exact syntax

    V(t) = λv r y.y (v v t R Q),
    S(t) = V(t) V(t) t R Q.

Here t can be an open parameter. The decoder and code are the
original R,Q for F. Unfolding gives S(t) = F(S(t)) even openly.
Under the two-class hypothesis

    S(t) = X                 for every closed t.

For completeness, suppose two closed arguments a,b give X,Y in
that order. Search on the syntax of a closed input T for finite
β-conversion certificates S(T) = X or S(T) = Y. This always
terminates and exactly one answer is possible. Build a closed
term T which performs this search on the code of its own syntax
and returns b on the first answer and a on the second. Explicitly
take T = B ⟦B⟧ where B on input a numeral e forms the code of
the application of the term coded by e to the numeral for e.
It then makes the test and chooses the indicated branch.
These are finite syntax operations and a search over finite
scripts as in [A012](../research/approaches/A012.md). The test
does not evaluate T to get its code. Either answer contradicts
congruence. Since some normal tag gives X, all closed tags do.
This argument also explains why the exclusion of Y as a tag in
the one-sided OR case alone gives no contradiction.

In contrast, for h as chosen above, h(S(z)) needs z. Suppose
there were a z-free reduct. Substitute a literal normal tag wᵢ
representing X in the whole reduction. Track the supplied seed.
To see exactly which sites to mark, first work on the **open**
path. Mark just V(z) V(z) in S(z). Maintain disjoint marked
subterms, each still V(z) V(z) up to renaming. The only free
variable there is z. Rename all surrounding binders away from z.
Both halves are normal, by the same syntax check as
[halfNormal](../formal/FrontierResearch/BohmSeed.lean#L111) with
a variable in the tag position. A step at a mark replaces it by

    λr y.y ((V(z) V(z)) z R Q)

with the unique child seed marked. A step strictly inside is
impossible. A step above the mark cannot use the mark itself
as the λ of its redex, since the mark is an application. When
the mark occurs in the body it contains no bound variable of
that redex. When it occurs in the operand the step copies it
once per use, possibly zero times. Disjoint steps do nothing
to it. This proves the invariant for every finite prefix, also
with separate colors and repeated normal tags.

A z-free endpoint has no marks. Substitute the normal tag along
these same steps only. No assertion about lifting a new redex
created by substitution is needed. Translate the tracked path
back to the formal calculus. The source becomes h(x) up to conversion
and the endpoint has no formal x. This contradicts the first
erasure fact.

Thus h(S(z)) is constant b on **all closed substitutions** and
still has no z-free reduct. This is an explicit failure of the
inference from all closed substitutions to an open equation
under the hypotheses. In this construction the open input to h
itself satisfies the fixed equation, so passing to complete
orbits does not remove the distinction.

### In XOR the other target works too

There is a second choice in the XOR case. Put

    h′(t) = P(P(t,Y),t).

This gives Y at both X and Y. If h′(F^n z) could lose z, the
identification argument would make

    P(P(F^n u,Y),F^n v)

constant on all closed pairs. But at X,X this gives Y and at
X,Y it gives X. Thus h′ also needs its input at every depth.
Everything below works at both targets in XOR. In OR it is proved
at Y.

### Arbitrarily many surviving groups invisible on the fixed classes

Choose h as above, writing B for its common value on X,Y. For any
positive m take a binary tree on m separate inputs using P at
its internal nodes. Let D be the resulting term, using the lone
input for m = 1. Put

    W(t₁,…,tₘ) = h(D(t₁,…,tₘ)).

This is B at **every** tuple of fixed classes. Indeed D stays
inside the two classes by the assumed table. But when all inputs
except the jth are X, the open expression reduces up to conversion
to h(F^e tⱼ), with e equal to d times the path length from that
leaf to the root. This follows from the open axes. In particular
the corresponding formal input cannot disappear.

Supply the jth argument by S(wⱼ), for any prescribed list of closed
β-normal tags wⱼ, allowing repetitions. Mark the supplied seeds
by the respective leaf numbers. Colors here record ancestry.
Separate copies are used even for identical tags. Then the following
hold at **every** ordinary reduct of this closed representative
of B.

1. Each color has a surviving seed. Thus a list of m identical
   tags forces m disjoint literal occurrences of the same seed.
2. Replace the surviving seeds of any colors by λr.p(Uⱼ) with a
   fixed input Uⱼ of one's choice per color. The resulting term
   still represents B, for every combination of choices.
3. Replacing all seeds of just one color by λr.p(x) with a formal
   fixed x cannot give a term convertible to an ordinary closed
   term. Thus item 2 is a statement about closed fixed inputs.

For proof, ordinary paths lift to the colored syntax since the
halves for every tag are normal. An unfolding retains the color
on the child seed. At an ordinary substitution copy or discard the
whole marked site. The marks start disjoint and remain so. Interpret
each chosen color by λr.p(Uⱼ), leaving the other colors at their
ordinary seeds. This interpretation respects unfolding by fixedness.
The jth source call now represents Uⱼ, or X when unchanged. This
proves 2. Interpret just one color by λr.p(x) instead. The source
becomes h(F^e x), which cannot convert to an ordinary closed term
by the erasure calculation. This proves 3 and forces 1. No
decidability of the color history from the final syntax is claimed.

As a result, from **any** representative of B one can reach a
reduct with these properties continuing on every further
reduction. Join it with the displayed representative by confluence
and retain that representative's marks along the joining path.
The reduct can depend on the finite list of tags.

There is also a version using only ordinary open terms. Put
S(zⱼ) at each input with a distinct fresh free variable per leaf.
Every closed substitution yields B. Yet after any subset of the
variables has been replaced by arbitrary closed tags, every
remaining variable is needed. Indeed if the jth could disappear,
specialize all other remaining variables to closed tags. This
would leave an erasing path at j, although the term converts to
h(F^e S(zⱼ)) = h(S(zⱼ)). This contradicts the free-tag test.
Binding all m variables in a fixed order, with any chosen subset
replaced first by normal tags, gives 2^m different closed classes
which agree after application to every m-tuple of closed terms.
Different surviving subsets are distinguished by opening the
common list of binders at fresh variables and using confluence.
These classes have not been shown to solve the original equation.

### Which operations could change the table?

The following restrictions start with one P obeying its table.
They test ways of finding a second value before one assumes the
table is universal.

**OR without a swap.** For any closed operation on any number of
inputs compare two fixed tuples in increasing coordinate order
X < Y. The outputs cannot be Y on the smaller tuple and X on
the larger. Indeed hold the unchanged coordinates constant and
put a single variable in **every** changed coordinate. This would
be a closed unary interchange. Even the values on intermediate
tuples need not be fixed for this argument. Consequently, a
second open-axes operation cannot give XOR. To differ from OR it
must leave the fixed pair at (Y,Y). This applies in particular
in the one-sided erasure case above.

**XOR.** Compose P, projections, fixed constants and arbitrary
closed unary maps sending the pair into itself, allowing copying.
Every resulting truth function on the pair is affine over the
field of two elements. Indeed each unary truth function has the
form a + b t and P adds its two inputs. A binary affine function
with the two unit equations has constant coefficient zero and
both other coefficients one, so is XOR again. This also covers
any additional operations already affine on the pair. To get a
different table by such compositions needs a nonaffine operation
or a calculation outside the pair.

One might try adding a correction by P in the XOR case. A term
A(u,v) giving X on both formal axes and Y at (Y,Y) would work
in P(P(u,v),A(u,v)). But there is no such A. To see this, suppose
A(x,X) and A(X,y) both convert to X with independent formal
fixed constants x and y. By confluence the first has a reduct
without x. Replace the ordinary X by a literal tagged solution
and join again, retaining a reduct without x. Lift that path
with a marked seed for the supplied solution, leaving the x
rule unchanged. Translating that mark to λr.p(y) shows that
A(x,y) converts to a term without x. Setting x to X now shows
that this very term converts to X by the second assumption.
Thus A(x,y) itself converts to X. The lifting is valid with
the extra x rule because F is closed and introduces no marks.
This argument requires only taggedness of X. It rules out the
proposed two inactive axes even when formal conversion is allowed
instead of an open β-equation.

**OR with a swap.** At the level of the two closed classes a
swap gives negation and P gives disjunction. Applying negation
to the disjunction of two negated inputs gives conjunction.
Taking the conjunction of the disjunction and the negation of
the conjunction gives XOR. This produces a second table with
the unit equations on the two closed classes only. None of
these truth function calculations proves the required formal
unit equations. In particular the conjunction just constructed
cannot have both formal axes equal to X by the preceding proof.

The surviving groups above also differ from the identity tests
of the earlier [independent-group control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/f1e61fa44c17686ef17bde210dd8c3498167f3b5/notes/duplication-groups.md).
The outside observer h is constant on the fixed pair. Its closed
test alone would even allow empty groups. Formal dependence is
what proves that every one of these particular groups survives.

### Scope and obstruction

The above proofs are ordinary β arguments. The open free-tag test
uses a closed program template already present in C012. Its
application to each closed tag is a solution, while an expression
with a free tag is outside the count. The infinite classifier
control of the previous section has two different off-axis entries
and fails the universal-table hypothesis. With only one fixed
class the diagonal distinction proof has no two test inputs.
The use of injectivity here is through the previous transfer from
universal projected constancy to the open table downstairs.

The argument needs only **one** P with the given open axes and
the stated table. Universal constancy would impose it on every
such P. The free-tag argument shows why one cannot infer erasure
from testing even all closed tags. Survival of the recorded groups
does not imply that changing some group must change its closed
value. No contradiction to XOR or OR, or proof of a two-class
example, follows. Can the universal quantifier over P convert
one of these surviving groups into a different off-axis test
while keeping both formal one-name equations?

## Overlapping groups · approach before proof

13 December 2026 · [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89)
· follow-up from 5b613e1f6c7bed3fd8f063f41042bba3c081f154.

Work in one expression representing X. Select two sets of sites
that separately recover the formal fixed input. They may overlap.
Put a binary witness at the shared sites. Test the symmetric
difference in XOR and the union in OR. Next split the surviving
groups of the previous proof into smaller parts. Check which
selections are ruled out and what would actually refute universal
constancy. Keep the formal single-input condition explicit.

## A test using all binary witnesses at once

**Ordinary result.** Assume the same injective two-class setting
at matching anchors. Use X as zero, Y as one. Pick one open-axes P
whose table is XOR or OR. The issue is whether every other history
must give its same value b at (Y,Y).

Take **any** closed expression E with n argument places, where
E(X,…,X) = X. A place may be used several times. For a subset A
of the places let E_A(t) put t at A and X elsewhere. Call A a
unit if E_A(x) = x in the formal calculus x → F x. Write v(A)
for the closed value E_A(Y). Then v(A) = Y for a unit. The
converse is not assumed. Under universal constancy, for **every**
two units A,B, including overlapping ones, we have

    XOR      v(A △ B) = X,
    OR       v(A ∪ B) = Y.

Here △ denotes symmetric difference. In either line **one
violation** gives another actual off-axis value and hence unbounded
projected rows at the matching tags in the full collection. The
test allows any output outside the fixed pair as a violation.

**Proof.** In E insert the following terms with distinct formal
fixed inputs x,y.

| place | inserted term |
|---|---|
| outside A ∪ B | X |
| A only | x |
| B only | y |
| both | P(x,y) |

Erasing y leaves E_A(x) = x, since P(x,X) = x formally.
Erasing x gives y. Thus this is an admissible two-name
description, with one name assigned to each of the two chosen
tags. At Y,Y a shared place contributes b. The body has exactly
the value in the corresponding line. The actual readout applies
one more F. Since F b = b and F is injective, a different body
value gives a different readout. The earlier realization and
matching-anchor proofs give genuine paths on both sides. The
shared sites in E have been replaced by a term. We did not
assign two different inherited seed colors to one literal site.

Conversely these tests over all E imply universal constancy.
For any other history take its open-axes term as E with two
places and use the singleton units. The value being tested is
the off-axis entry of that history. The point of the forward
implication is to allow **one** existing marked expression,
including different paths of the **same** tag, to test many
further witnesses.

### Using actual surviving sites

In a closed representative of X choose disjoint literal normal-tag
seeds from the preceding construction, with repetitions allowed.
Abstract their sites by replacing seed i by λr.p(tᵢ), with a
separate place tᵢ for each selected occurrence. This defines E.
Putting X at every place restores the representative, since all
these tagged solutions represent X. One may group the occurrences
by ancestry and use one place per group instead.

Two paths of a single tag to the same loop endpoint give an
example. Apply the endpoint to R,Q and use the union of their
marked sites. The two sets of sites are units, since on each path
changing its marks to λr.p(x) makes the readout x formally.
The two sets can overlap. The preceding proof converts their
symmetric difference or union test into a test at the original
pair of distinct tags.

In fact it suffices to check pairs of paths from **one prescribed
tag** at X to a common loop endpoint. To see the reverse reduction,
take any E,A,B as above. Mark its places by formal constants
indexed by the names a,b of two paths of this one tag. Use
x_{a} on A only, x_{b} on B only, x_{a,b} on the intersection
and X elsewhere. Each singleton restriction is the required
formal constant. Take the pack of the body translated to seed
constants. The realization proof works unchanged for this direction
with one tag. Join each singleton restriction with the corresponding
colored source loop, lifting both suffixes in turn. Distinct tags
were used to deduce a pack shape from an arbitrary common endpoint,
whereas here we start with a pack.

Reading the resulting endpoint after changing the symmetric
difference or union of the two sets of final marks gives exactly
F applied to the respective v above. Indeed each subscript keeps
its membership pattern through copying and unfolding. Interpreting
a selected subscript by λr.p(Y) and the rest by their literal seeds
respects these steps. The extra F is just the pack readout.
Injectivity and fixedness of b preserve any violation. Thus this
one-tag test is equivalent to the full test. It still quantifies
over pairs of paths, with no assertion that the two paths must
have a nonempty intersection.

If a chosen group is transported further, all its descendants
are changed together. The step argument for formal replacement
preserves both tests. In particular a surviving group whose
formal replacement still needs x cannot simply be dropped.
Splitting that group into new places at a later reduct allows
more possible subsets. No claim that they are units follows
from survival.

### XOR imposes a counting bound even on parts of groups

Let U be the family of units and W the family of subsets with
v equal to Y. Identify subsets with binary vectors and add by
symmetric difference. Then

    U ⊆ W,       (U + U) ∩ W = ∅.

More strongly every element of U + U gives X, including when
other subsets have nonfixed values. If U is nonempty choose
A in U. Translation B ↦ A + B embeds U into the sets of value X.
Consequently

    |U| + |W| ≤ 2^n,        |U| ≤ 2^(n−1).

Equality in the second bound determines the entire truth table.
Indeed W = U and U + U is exactly its complement K. Every
translate A + U with A in U exhausts K. For A,B in U, adding
A + B therefore preserves U. Thus K consists of translations
preserving U, contains zero and is closed under addition.
No member of U preserves U since its translate is K. Hence K
is a subgroup of index two, and v is the parity of membership
in some nonempty selection of the coordinates, with zero read
as X and one as Y. Explicitly, mod K each singleton contributes
zero or one, and each set is the sum of its singletons.

For a local test, let L be a unit leaf group and C a proper
subgroup of its surviving sites that is itself a unit. Then
v(L ∖ C) must be X. Thus a nonfixed remainder also refutes the
universal table. In particular a unit leaf cannot split into
two units in XOR.

Next let a hidden group G be partitioned into units L,R. For
any further unit C inside G the two sets L △ C and R △ C
are complements inside G, since L △ R = G. **Both** must
give X. This tests a new partition even when C crosses the
two old groups. The statement uses C as a formal unit, which
is stronger than observing v(C) = Y.

### OR imposes a covering restriction

A set D with v(D) different from Y cannot be covered exactly by
two units, even if they overlap. For nonempty D at most
2^(|D|−1) subsets of D can be units. Pair every subset with its
complement inside D. At most one of the two is allowed.
This bound needs only the disjoint case. The overlapping test
also forbids, for example, two units each missing a different
single place of D. When a swap is absent, the earlier monotonicity
test already rules out X on the union of two units. The new test
forbids **nonfixed** values there as well.

### Test on the groups actually constructed above

For XOR use h(t) = P(t,t) on the tree D with m leaves. Before
identifying copies, there are 2m places, one per leaf in each
copy. Equivalently use E = P(D(first list),D(second list)).
Each singleton is a formal unit by the open axes, and every
subset evaluates by parity. Each original hidden group consists
of a pair of corresponding leaves. It has value X and is
formally essential by the preceding proof. It is already the
union of two units. Even if every odd subset were a unit, the
symmetric difference of two such subsets would still have even
size. Thus **no regrouping of whole leaves** of this tree can
give the required violation. This includes any further reduct
when each leaf's descendants stay together.

For OR the hidden groups were constructed at Y. Restore the
X anchor before testing by giving the held Y its own place.
Thus take E = P(D(first list),t) or its transpose, with a new
last place t. All singleton places are units and every nonempty
subset gives Y. Setting t to Y recovers the previous construction.
The union of any two units is nonempty, so no regrouping of
these whole places works either. Treating the expression already
held at Y as a representative of X would be invalid.

These checks also work for arbitrary trees formed from binary
operations with the same table and the formal unit equations,
using separate leaves. They show exactly why finding more
surviving groups by the previous tree procedure does not by
itself break universality. The counting and covering tests
continue to apply after splitting the individual leaves at
later reducts, where the tree truth tables no longer specify the
new partial changes.

**Remaining question.** Does splitting descendants of a single
leaf, or comparing two paths with different ancestries at one
ordinary term, force a violation of the symmetric difference or
union law? Neither a violation nor an exclusion of the two-class
case has been proved here. These are ordinary arguments about
the full collection of histories, with no closure assumption
added to the restricted families.
