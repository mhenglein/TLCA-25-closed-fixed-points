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

    B[i,j](u,v) = F^i (B(F^j u,F^j v)).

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
