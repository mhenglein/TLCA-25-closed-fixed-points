# Which arguments must a comparison duplicate?

24 December 2026. Base 8d638fa0de90c7c202ac4b6e71390a3105ad77a7.
[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8046100691) and
[external test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8046416932).
Ordinary argument for review. The address words in §3 come from
the parallel work on static paths. The backwards traversal in §4
asks a different question about the same comparison.

## 1. Two necessary duplications

Write P = Ω K₀ and Q = Ω K₁, with Ω the usual self-loop and
K₀ and K₁ the two binary projections. Let H(t) be a finite term
with a distinguished free variable. Other free variables are
allowed. Suppose

    H(P) →* S ←* H(Q).

**Claim.** If H(t) has no reduct covering every free t by
root-active subterms, the two finite reduction paths, taken
together, must do both of the following.

1. Duplicate an operand containing an application.
2. Duplicate an operand containing a variable occurrence bound
   by a lambda **above** the redex.

Here and below duplication means a contraction (λx.M) N with
at least two free occurrences of x in M at the time. The
operand is N. The two arguments below allow different
contractions. A [further argument](copied-arguments.md)
gives a single contraction with both properties and an
actual use of the outside variable by the copied operand.
Ignore internal stutters of the two fillings when counting
these witnesses. There is also a test on the actual uses in §6.

In particular, reductions duplicating only closed arguments
suffice to imply a cover, however often an argument is copied.
The second test even allows free names that stay free. A common
reduct by paths performing no contractions under binders is an
example. The first test separately allows duplication of
variables from surrounding scopes and of any string of lambdas
ending in a variable.

The two tests can also be applied to the paths **out of S**
constructed in [binding order §2](binding-order.md#2-one-walk-with-no-fixed-bundles).
The original equality and the outgoing comparison need not use
the same redexes.

For the counting question, use H(t) = U(t) from
[the free-label test](cover-test.md#4-testing-the-free-label).
Under a finite count there is a collision at these inert inputs
as well as one at normal labels. If even one witnessing pair
misses a required duplication, the test gives an open power
covered at all argument occurrences. Counting the solutions
after that step remains necessary. We do not prove that the
required duplications are impossible.

**Route.** Record each finite part between stops by addresses in
one fixed term. There are finitely many possible initial letters
but unbounded lengths. A pair of substitutions on words expands
the record in two ways to the very same earlier computation.
The two lengths cannot tie inside a record. Thus at each step
the shorter side has to produce a known next symbol. With
forward addresses the uncertainty is the code of a saved operand.
By retracing how the argument was supplied we can instead put
the uncertainty at the choice of a particular bound occurrence.

## 2. Two comparisons with the same property

Use [the walk without fixed bundles](binding-order.md#2-one-walk-with-no-fixed-bundles).
A segment begins with an empty stack, goes through zero or more
ordinary visits and includes one final stop. A stop can be a
display or the early inspection of a matched application. It has
empty stack, and a continuing choice enters a child directly.
Only a push a, its pop b and the lookups of that very binding
are ordinary. The intervening visits strictly between a and b
will be called its wait. They all occur in that segment. Lookups
can come much later.

Here is precisely what we need. There is a source walk and a
target walk. Two fixed finite reduction paths take the former
to the latter by deletion of bundles. At the two ends of a
path we identify terms that have the same tree of addresses
and the same machine behavior on the walk. Thus both maps
have the same source address sequence and the same target
address sequence. They preserve the division into segments,
the stack links and the references of all surviving visits.
The target segment lengths are unbounded. The two lifts of
each target stop are the **same source visit**. The two lifts
of each ordinary target visit are **different source visits**.

For the outgoing paths take S as source and the common open
join L at the two fillings as target. The lift and link
properties follow directly from the walk construction.

**Long segments recur with bounded gaps at every fixed threshold.**
Here is a short argument using the repeated comparison in that
construction. On each new level the ordinary visits correspond
to matched edges at the previous level. An ordinary visit matched
to itself would lift to one matched to itself on the old level.
A segment with m > 0 ordinary visits therefore projects to
strictly fewer. Otherwise both paths would retain all m and the
increasing matching would fix them all. A segment with no ordinary
visits stays that way.

Fix d ≥ 0. After d projections every segment starting with at
most d ordinary visits has only its stop left. Consecutive
such segments give a literal descent in the finite term on
that level. Each choice takes a direct child and no lookup
intervenes. Hence there are at most D+1 of them consecutively,
where D is the depth in edges of that term. The same proof starts
at any level. In particular it applies at S and at the next
level, which are the two targets needed below.

For the original paths lift them to e and g from H(t), ending
at E(t) and G(t), with E(P) and G(Q) both S. Internal filling
steps have been omitted. Use for L the join by developments of
residuals of e and g. This is a choice allowed in the outgoing
construction. We recall two details of the square to justify the
use of **these** paths.

* On an ordinary run up to a display the bottom visits are
  exactly the source visits surviving both paths. They have
  the same source identities by either route around the square.
  For two developments mark the applications at the source,
  allowing two marks on one redex. Either side deletes exactly
  its marked bundles and carries the remaining marks at the
  surviving applications. The two second sides therefore
  remove the rest of the union. This is [the marked application
  calculation](persistent-cuts.md#2-what-one-reduction-removes).
  Tile the finite rectangle for e and g by these squares.
  On moving one edge across a path, a survivor of that edge
  survives the moved path just when its origin survives the
  old path, by induction over the squares. Iterating over the
  other path gives the assertion for the rectangle. Both
  increasing lifts enumerate the same ordered intersection, so
  they agree at every bottom index. In particular two visits
  on the intermediate sides have the same H origin if and
  only if a single bottom visit projects back to both.
* Apply this first to the provisional run to the next display.
  At an early inspection the two copies of the same chronological
  S visit project to the same bottom visit by the loop condition.
  Thus they come from the very same H visit. Truncate there and
  choose the same child.
  Its closure and older links still project, so the argument
  repeats at every later segment. The same applies at an
  ordinary display.
* More explicitly, induct from the previously chosen open
  closures. The H closure reduces along both sides to the focus
  at L, so it too has a first display. An empty-stack visit to
  free t would survive to L as that variable display, excluded
  by equality at the two inert fillings. With arguments the
  permanent application stops first. The same argument applies
  to E and G. At each choice the retained children project
  separately. Thus none of these walks enters a filling. The
  surviving runs at E and G give the same run of S at their
  respective fillings. Use the actual filled paths with internal
  stutters omitted for the original word maps. It suffices that
  the two binder maps agree **on visited variables**. Inside
  the unvisited projections K₀ and K₁ the binder maps differ.

Now if the two lifts of an ordinary S visit to H coincided,
it would survive both sides and its images would match to
each other in the outgoing comparison. That would be a fixed
ordinary visit. We have proved the required property with H
as source and S as target. This reasoning only uses finite
prefixes. Bound indices can be used throughout. No particular
representative of a binder name matters.

## 3. Forward words

Use 0 for an operator or a body, 1 for an operand. For one
step at address r contracting (λx.M) N, each node v in the
contractum term has an old address o(v). Unchanged nodes keep
their position. Nodes from M use prefix r00 in the old term,
and nodes from a copy of N use r1. Assign v a nonempty word
ending at o(v), with the following extra letters in order.

* At the root of the replacement prepend r and r0.
* At the root of a copy prepend the old address of the
  particular x that led to that copy, after any letters just
  specified.

Both apply if M is x. These words expand the target run to the
source run exactly. Each visit to the contracted application
is followed by its pop and the body root. Each lookup of this
allocation enters the operand immediately. Conversely the body
and the operand can only be entered in those ways, since that
application is deleted and is never inspected. All remaining
visits correspond to their actual origins, including the
particular copy entered in a lookup. This is also the argument
for chosen children after a stop. Compose the word maps along
the paths, applying the last step's expansion first. Write p
and q for the two resulting nonerasing maps.

The first-address map takes operand positions to operand
positions. At a replacement root it gives the former redex, at
a copy root below it the variable occurrence, elsewhere the
ordinary origin. Each keeps the final incoming edge 1. The
only possible collisions are between corresponding **proper
interior** nodes of copies of N. The copy roots themselves
have different first letters, and deleted positions cannot
also be surviving origins. Thus on operand positions the map
is injective unless N was duplicated and itself contains an
application. This implication composes.

In the forward word a push leads to its operator, and a pop
to the body. A lookup leads to the operand of the supplying
push. If this push was in the present segment even its address
is known. Indeed one can maintain the current environment
symbolically, giving the starting free references unknown
values and recording each local binding and its saved
environment. After a jump to an older operand one can reset
the environment to unknown older values, keeping the pending
stack. The older environment cannot contain a newer allocation.
For a lookup of an earlier binding the
incoming edge 1 is still known. This is the one case where
the first-address test is needed.

Both lifts of each visit end at the last letter of its block.
Thus within a segment equality of the two expanded prefix
lengths holds after the stop and at **no** earlier nonempty
prefix. The decoding argument in §6 gives the first test.

## 4. A word with backwards traversals

Here is a different expansion of the ordinary machine walk.
It uses the idea of backtracking at a variable, as in the
[interaction abstract machine](https://arxiv.org/abs/2002.05649).
We give the definition and the needed properties directly.
In particular the claims about two reduction paths do not
follow from a complexity estimate for that machine.

Use positive and negative copies of each node address. For
application nodes also use two **turns** marked > and <.
Write inv for reversing a word and interchanging signs and
interchanging the two turns. Write visits by their addresses
in words but retain visit identities when discussing origins.

Every original visit contributes its positive letter, including
the stop. At a lookup x of a push a popped at b, immediately
after x⁺ put

    b⁻  inv(W)  a<,

where W is the full expanded word strictly between a and b.
The final a< is a turn, not an ordinary a⁻. W exists already
when x is visited. This recursion is finite even when a comes
from an earlier segment. Its reversed unit is

    inv(x⁺ b⁻ inv(W) a<) = a> W b⁺ x⁻.

For instance write I = λz.z. In (I I) T the push of T waits
through an application of I. When the second I asks for T,
the backwards traversal includes the earlier trip to I's
own argument, now in reverse. No stop can be in a wait.

**One-step expansion.** Take the positive images in §3 and
replace each inserted lookup u of the contracted redex r by

    u⁺ (r0)⁻ r<.

The two inserted visits at the replacement root are ordinary
positives. The final origin letter is also positive. The image
of a negative letter is inv of the corresponding positive
image. A turn maps to the turn of the same direction at the
old address, with **nothing** inserted.

To check the rule, the lookup of a deleted binding has an
empty wait, giving exactly the three letters above. For a
surviving binding the old word from its push up to and
including its pop is recovered by the positive push origin
alone followed by expansion of the wait and of the pop.
In the block decomposition of §3 each extra visit *after*
the push through the pop belongs to the block of a later
visit in that interval. Extra visits *before* the push
do not belong to it. Invert this calculation and replace
the reversed push by the turn. This gives the expansion
of the replay at every surviving lookup. Induction in visit
order justifies using the rule for the earlier waits in the
calculation. Reversing a replay exchanges the two turn
directions, so that case follows as well.

For example, contract the outer I in I (I T). The push of
the remaining I T is reached through the three visits to the
outer identity. Its replay at the lookup of T must stop at
the inner push. Replaying the three visits again would be
wrong. This is why the turn has a separate letter.

**Where can the lengths tie?** A positive letter has its
actual source origin at the end of its block. A negative
letter has it at the start. A turn has both. These assertions
compose, since the anchor keeps its kind and sign. They also
identify the underlying ordinary visit when it is being
read inside an earlier wait, by the calculation just given.
A position in the expanded source word specifies one such
visit even when that visit occurs repeatedly in replays.

Thus a cut after a positive or before a negative cannot give
equal lengths in the two expansions if the anchoring visit
is ordinary. Either side of a turn also works. A regular
negative is never immediately followed by a regular positive.
Indeed forward units start positive and end positive or at
a turn. Inside the lookup unit use induction on the wait.
The forbidden adjacency is preserved by inv. No stop can lie
in a wait. Thus an anchor at a proper internal cut is ordinary,
even inside a replay from an earlier segment. Its lifts differ
by §2. Hence no nonempty proper prefix can tie. The final stop is a
positive letter with the same lift, so the lengths tie at
the end.

## 5. Reading from the beginning of a segment

The first letter is a positive node. Given a nonfinal prefix,
the following rules determine the next letter except in one
specified case. Use just the signed addresses and a stack,
initially empty.

* A positive application, including >, pushes its sign or
  turn and leads to its positive operator. A positive lambda
  pops. With an ordinary positive on top it leads to its
  positive body. With > on top it leads to **a negative
  occurrence of its own bound variable**. Only here is an
  address still to be decided.
* A positive variable leads to its negative lexical binder.
  A negative lambda pushes < if just entered from a positive
  variable and an ordinary minus otherwise. A negative
  application pops the corresponding sign or turn. At < go
  to the positive operand of this application.
* In the remaining negative cases travel to the parent. From
  an operand this is its application marked >. From a body
  it is a negative lambda. From an operator the application
  takes the negative sign or turn on top of the stack.

All statements about moving on assume that there is a next
letter in the segment. No polarity convention is needed for
a free head that ends the segment. Here is a verification.
A wait is a balanced sequence of complete ordinary push
through pop intervals and individual lookup units. This
holds also for the ordinary visits before the final stop.
In a forward interval the end lambda pops the ordinary
push. A reversed lookup starts with > and its end lambda
pops that turn before the negative variable. In a reversed
interval the negative lambda similarly pairs with the
ordinary negative push, except that inversion inside a
lookup puts < there instead. All the intervening pieces
balance by induction. Hence the stack distinguishes these
cases. Finally a move backwards over an operator edge or
body edge goes to the unique lexical parent. The forward
predecessor of a visited operand root inside a wait was the
end of an expanded lookup, namely <, so the reverse visit
goes to >. It cannot have been a chosen child at an earlier
stop inside that interval.

For any one lambda in the target, consider its bound variable
occurrences. The first symbol of the image of a negative
variable is its **old variable address** with negative sign.
It is the last symbol of the positive expansion with sign
changed. The old binder is the origin of the target lambda,
by capture avoidance. If two occurrences at this one target
binder have the same old address in a single step, they are
in distinct copies of the operand. Their binder cannot be
inside the operand, since then it too was copied and they
would have different target binders. It must be above the
redex. In particular a copied closed term with many local
variables causes no ambiguity. These injectivity tests
compose along a path since corresponding variables remain
bound to corresponding binders.

## 6. The decoding argument

In either version let w be a target segment word, and p and q
its two expansions. We proved

    p(w) = q(w),
    |p(u)| ≠ |q(u)|   for every nonempty proper prefix u of w.

After the first letter, suppose the prefix u is known. Stop
exactly when the lengths agree. Otherwise, say |p(u)| is
smaller. The next letter v must satisfy

    first(p(v)) = the letter of q(u) at index |p(u)|,

starting at index zero. If q is shorter interchange the maps.
The shorter side can switch within one segment, so each test
uses injectivity of both maps. Absence of the corresponding
duplication on both paths gives this by composition.
In the forward version this determines the address of an old
operand whenever the relevant map is injective on operand
positions. In the backwards version it determines the only
decision in §5 whenever it is injective on the occurrences
of the given binder. Thus under either respective injectivity
condition two segments starting with the same letter have
identical words. This needs no termination argument for
guessed continuations. Compare two actual finite words up
to the first difference.

The finite alphabet gives only finitely many possible initial
letters. Hence the lengths would be bounded, contrary to §2.
Even the longer encoding still has at least one letter for
each ordinary visit. This proves both tests.

**Actual alternatives.** Use only the words that occur on this
one walk. Call a nonempty prefix of a segment a branch if there
is a second segment with this prefix but a different next letter.
It cannot happen that one word stops there and the other
continues. The two next letters at a branch have the same first
symbol on the shorter side. Thus the two actual continuations
witness the collision, at an old operand in §3 or at two
occurrences of one variable in §5. In a composite map take the
first step going back at which the two positions coincide.
It is a duplication of the specified kind.

Fix k. In either encoding the words with at most k branches
are a finite set. The first letter and the list of choices at
the branches determine the word, since the first difference
between two words with the same initial letter would be at a
branch. This is a counting argument, with no decision procedure
for which prefixes actually occur.

Consequently, beyond a single bound on ordinary length, **each**
segment has more than k branches in **both** readings. Such
segments recur with bounded gaps by §2. One can even fix a pair
of responsible steps and have arbitrarily many branches of
each kind witnessed by that pair in the same segment. Choose
a most frequent step for each reading on each of a sequence of
segments with counts tending to infinity. Some pair recurs
infinitely often, and there are only finitely many steps.

The count is of positions in the respective encodings. In the
backwards traversal one occurrence can be visited many times.
There is no assertion that the same competing segment witnesses
two different branches, or that the two steps are identical.

For the original and the outgoing comparisons at once, use the
same segment indices. The second target is a projection of the
first, so sufficiently many visits on the second suffice for
both. This also gives a fixed choice of four steps along a
subsequence, two per comparison, allowing coincidences.

## 7. Checks and limits

Run `python3.12 -IB experiments/resolution/walk_words.py` with
Python 3.12.5. It computes a reduction by substitution on
indices, runs the target, and runs each earlier term by
retaining visit kinds, binding links and child decisions.
This lifting step does not use address images. It compares
the resulting replay words with the images computed from
the syntax, including the stop positions. A separate parser
checks §5 without access to the machine environments.

* Twelve chains of identities compare deletion at the two
  ends. The ordinary visits move and there is no internal tie.
  Six more pairs use the [finite chains](binding-order.md#actual-comparisons-of-any-prescribed-finite-size)
  with a fixed controller. The controls include 77 distinct
  turn letters per step summed over steps where using the
  full reversed image would wrongly add a prefix.
* In (λa.((λx.x x) a) (f v)) I the duplicated operand is
  just a. Both negative occurrences are used in replay and
  have the same initial symbol under that contraction at the
  same surviving binder. In ((λx.x x) I) (f v) the two copies
  have distinct binders. These test the local distinction,
  without asserting a counterexample to covering.
* Seed 251225, 12,000 samples of depth at most six and at
  most five contractions. Of these, 2,869 had no step and
  6,553 did not complete under the policy and limits.
  The remaining 2,578 scripts had 5,588 steps, including
  72 open duplications, and 8,912 stops. Bounds are 400
  ordinary machine iterations per run and 40,000 expanded
  letters. The policy may run past a permanent application
  into a stuck state. It may also inspect any retained
  application at empty stack. These tests of the word rule
  do not need or verify the global loop test at inspections.

The [external Lean input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8046416932)
has SHA-256 `7c6e3ca2449fd99803333d144666e2c8ae83760a6ee1461364184f94f09ff5e5`. From formal/ at the stated base run
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
Lean 4.33.1 reports propext, Classical.choice and Quot.sound.
It proves uniqueness from a first letter assuming the word
equation, the two anchoring rules, the adjacency test and the
local test for possible next letters. The machine and reduction
arguments establishing those hypotheses are ordinary arguments.

An [independent review](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8046693912)
provided the shorter length proof in §2. The source-first replay
gave 1,404 completed random rectangles and 60 controls. Nine
cases were incomplete. The review's separate Lean test checks the
ordered intersection property and pasting under the stated
deletion assumptions. Its SHA-256 is
`ea11d4cedd36071159b56c0feae29970cd4d09476142277b0dd589dcee9c6839`. The command above at ef96b7b
gives PASS with at most propext and Quot.sound.

The [test of actual branches](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8046759747)
checks injectivity of the branching code for an arbitrary
prefix-free language and the recurrence of long segments under
the shrinkage and finite-depth conditions. SHA-256
`b1abdaf3849c3063eed436589c4716764c6dfa3678a56cad1f8fb29ff228c102`.
The same Lean command at ef96b7b gives PASS with at most
propext, Classical.choice and Quot.sound. For the code one can
include the empty prefix among the possible branches, or fix
the first letter and apply the test to the resulting tails.

The [independent review of §§4-6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8065333664)
tested 12,324 single steps, including 1,836 open duplications.
Its Lean input checks the adjacency rule under inversion of
nested waits. SHA-256
`60b86f093d349496179bf800c3cf939ee6af5157672b8a4d6213a837a63d3916`.
The command above at 8d638fa and 0b5d5f3 gives PASS with at most
propext and Quot.sound. Loop-free tests with ordinary visits
comprised 12 identity chains and 12 family comparisons. In the
latter the closed variant resolved 21 two-candidate decisions
by first letters and the open variant had 21 collisions.
These are local choices. All 325 observed actual branches
were at ties at loops. The 993 loop-free random pairs had no
ordinary visits and give no evidence for the harder case.

**Remaining question.** Can a single comparison keep both
types of ambiguity alive? In particular does the freedom at
a negative variable survive the restrictions imposed by the
history of the operand that was entered? The [whole replay test](copied-arguments.md)
restricts this freedom further. The general case is open.
