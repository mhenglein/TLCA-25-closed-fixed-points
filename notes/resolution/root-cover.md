# A collision forces a finite root-active cover

26 December 2026. Ordinary proofs for [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
[Independent checks and limitations](../../reviews/root-cover.md).

## 1. What is forced?

For example, if F is the identity, every positive open power reduces
to x. The input cannot be covered. Below we give one way of building
fixed points which, whenever this obstruction persists, separates
**all closed inputs modulo β**. The implication is one way. A term
can have a covered power and infinitely many fixed points.

A **zero** has no abstraction reduct. A display is a variable,
an abstraction or an application whose operator is a zero.
A term is **root-active** if no reduct is a display. A term is
**covered** in some specified names when a single reduct has each
free occurrence of those names inside a root-active subterm.
Test a subterm with outside binders free. Erasing all the indicated occurrences also qualifies.
Use finite terms and pure β throughout.

Here are the results.

1. For a finite open H and two lists of closed zeros a,b, with
   aᵢ ≠β bᵢ at every position, H(a) =β H(b) forces a simultaneous
   cover of all the indicated names in H. In particular, if H(t)
   is uncovered then u ↦ H(Ω u) separates all closed β classes.
2. For every closed F put

       I = λx.x,       D₀ = λd q a v w b.q I,
       P(t) = λx.x D₀ Q t (x x),                 U(t) = P(t) P(t),

   using a fixed closed normal Q with Q I →* F. Replace each
   application M N recursively by h M′ N′ and abstract the fresh
   h to get such a Q. Then F(U(t)) =β U(t) openly. If U(a) =β U(b)
   for **any** two inequivalent closed terms, some Fⁿ(x), n ≥ 1,
   is covered in x. Thus in the absence of a covered positive
   power, the single closed λt.U(t) induces an injection of the
   closed β quotient into the fixed points. Even U itself can be
   root-active as an open term, as for F = I. Coverage of U alone
   is insufficient.
3. In particular a finite fixed count requires a covered positive
   power. The remaining count reduces without loss to all closed
   solutions of finite systems of the form

       vᵢ =β λy₁…yₐ.Gᵢ(v,y),    Gᵢ root-active at independent v,y.

   Arity may be zero and different rows may have different arities.
   This does not classify the counts in those systems.

## 2. From a collision to two projections

Root activity is β invariant by confluence, since a display persists
under further reduction. It survives substitution. Indeed deterministic
weak head computation contracts at the root infinitely often precisely
for root-active terms. Otherwise it reaches a display or eventually
works in an operator unable to reach an abstraction. Conversely any
reachable display is reached up to its outer kind by weak head
factorization. The infinite root contractions replay after substitution.
Marked root-active sites can never supply an abstraction. They
transport through internal work, copying, erasure and substitution.
Thus coveredness persists under reduction and a β-equal presentation
suffices. See [the cover test](cover-test.md#1-three-tests).

Take a common reduct S of H(a) and H(b). On each path back to
the open syntax treat each occurrence independently, decorating
it with a reduct of its filling. Internal steps change just that
decoration. Other steps project to open steps, copying and erasing
decorations intact. No crossing step can take an abstraction from
a zero. Join the two open endpoints at L. Play these joining paths
from the two readings of S to get fixed finite reductions p,q to
decorated readings of L. The two ways of decorating S need not
use disjoint sites.

Assume H has no simultaneous cover. We recall the [construction
of a walk](binding-order.md#2-one-walk-with-no-fixed-bundles),
using only **one** comparison. Maintain an inlined source closure
C reducing along the projections to decorations of one uncovered
open focus R. Initially these are S and L. Inlining means substituting
the saved arguments recursively with their older environments.
Externally bound names opened in earlier segments are common fresh
neutrals.

R is not root-active, so it has a finite first-display calculation.
At empty stack follow a bound lookup. Stop at a lambda, a free
variable or a permanent application with zero operator. Otherwise
an application pushes, and its bottom argument is consumed in finite
time by weak head factorization. A bare distinguished name cannot be
reached, since then C gives conversion of the two unequal fillings at
that coordinate. Any other bare variable gives a vacuous cover. A
distinguished head with arguments stops at a permanent application
before entering a filling. The test for an abstraction in an operator
is unchanged by decoration, by projection and replay. Thus the two
calculations agree outside the decorations. The source also has a
display since it reduces to such a reading.

Project the provisional source run up to its first display along
p,q. For one contraction, a visit to the contracted application
loses its consecutive push and pop and all the lookups of that
allocation. Entry to its operand now goes directly to the particular
substituted copy with its earlier bindings. Every surviving visit
keeps its stack and binding links. A retained closure inlines to
a reduct of its former inlining. At a retained application this
holds separately on both children, including in an operand copy.
The contracted redex cannot be a permanent display. These are
the [one-step projection facts](persistent-cuts.md#2-what-one-reduction-removes).
They compose and apply also to a prefix ending at a retained
empty-stack application.

Match the two lists of survivors in order. If an empty-stack
push matches itself, interrupt **before** the earliest such push.
Inspect that very source application instead. Otherwise take the
display. Open the lambda or choose a child of the application
whose open focus is uncovered. Such a choice exists since two
covering reductions could be performed inside the application,
even at an early inspection. The child projections again give
the stated invariant. No one coordinate has to witness failure
forever.

Both stacks are empty at the chosen stop. Earlier matches cannot
cross it. Later lookups still match by owner and ordinal. No
earlier push is fixed, since a fixed push at positive height
would require a fixed bottom pending push. Nor can a pop or
lookup be fixed without its push. Continuing gives infinitely
many finite segments, every stop surviving both projections,
with no ordinary fixed match. This contradicts the [walk
theorem](nonfixed-walk.md). Hence the simultaneous cover exists.

For the injection in part 1 use Ω = (λx.x x)(λx.x x).
The permanent application Ω u is a zero, with Ω contracting
only to itself. Conversion of two such terms implies conversion
of their operands by confluence.

## 3. Protecting the label of the call

For arbitrary closed fillings at one name t the proof in §2 works
if no reduct of H(t) contains t as the operator of an application.
This property passes to subterms of reducts and to opening a binder
at a neutral. Inlined head computations before descent are reductions.
A crossing contraction would require an application with operator
t. The test for a lambda in the operator M of M N is unchanged as
well. Exposing t there first would violate the condition on M N.
The case of the bare name in the focus is excluded as before.

This condition holds for the open U(t). Indeed, writing K(a,b) for
P(b) D₀ Q a, one has

    P(a) P(b) → K(a,b) U(b),
    K(a,b) → D₀ D₀ Q b (D₀ D₀) Q a →* Q I →* F.

This also gives the fixed equation. Protect a whole U(t), whose
proper subterms are normal. On its contraction protect the next
U(t) and K(t,t) separately. In K only the indicated P redex is
initially available. The two occurrences of t then occupy the
third and sixth positions of the six arguments. Supplies after
the second are vacuous. Work in a discarded operand, or on Q I
under remaining binders, cannot change those supplies. While a t
is left, K cannot deliver a lambda to its exterior. Exterior work
can only move, erase or copy the protected pieces, closed apart
from t. This proves the condition by induction, including steps
under binders.

Now fix a collision at inequivalent closed a,b with common class V.
We have obtained a cover of U(t) in the **free** t. We will also
use the two closed paths to their common reduct. These are two
separate uses of the collision.

## 4. Two readings when calls can be nested

Along a history from a call, mark it with age zero. Carry marks
through copying and erasure. At the root contraction of a marked
P(a′) P(b′) mark precisely the successor U(b′) one generation
older. Internal steps can reduce the tags independently. Cutting
all surviving marks of age j to F^(p−j) x, with p above all ages
along the history, gives Fᵖ x up to β. Indeed the succession reads
as one application of K(a′,b′) =β F. Within that history the marks
stay disjoint.

Use red and blue for the two histories of the collision. Marks
of the two colors cannot coincide since their corresponding tags
would be convertible. Every proper redex of a call is in a tag, so a nested mark lies there. At the common endpoint
use just the outermost marks of the union. Replace a red mark of
age j by F^(p−j) x, a blue one by F^(p−j) y for a common positive
p above all ages. The result M(x,y) satisfies M(V,V) =β V, since
each restored call is convertible to V.

Use two tests on an open term T.

* Active(T) is root activity.
* Head(T) means some reduct has a variable head, with any number
  of arguments and **no** initial lambda.

For every open u and every surrounding term context C, the three

    C[M(u,V)],       C[Fᵖ u],       C[M(V,u)]                       (1)

agree on each test. To see the first comparison, restore every
outermost blue call by β equality. Compare with the cut of
**all** red marks. Outside the blue calls the readings agree.
Inside them the red cuts on the second reading can edit the tags.
The second comparison interchanges colors. We do not infer β
equality of the three readings. For distinct inert labels Ω N
with N closed normal the histories cannot nest and both open
β equations already hold.

**Why edits in tags preserve the tests.** Relate any two mixed
calls P(c) P(d) and P(c′) P(d′) at the same Q. Include identical
variables and close under application and abstraction. Add the
rule relating two applications which both take the same finite
number of weak head steps in their operators followed by one
root step, with related results. Take the least such relation.
This last rule relates any two K expressions. Both execute one
P and six D₀ contractions, the last at the root, and give Q I.

The relation is symmetric and respects simultaneous substitutions
of related terms. Induct on the pairing. In a call only the tags
change. In the last rule the indicated steps replay after
substitution. It matches each weak head step by one such step
with related results. In the call case use the K pairing and
the successor pairing. In the last rule remove the first step,
using determinism. In a structural application use induction on
the operators or the paired lambda bodies and substitution.
In particular the existence of an abstraction reduct agrees by
weak head factorization. At a permanent application only the
structural rule is possible, so both children pair. Thus displays
correspond, and a variable head is detected by following the
finite left spine of permanent applications to the variable.
This proves invariance of both tests. They are also β invariant
by confluence and persistence, giving (1).

## 5. From the open cover to one power

Use a covering history of U(t) from §3. Every remaining marked
call lies inside a covering site. Each contains the free t and
no proper subterm of an open call can be root-active since all
are normal. Take disjoint outermost sites. Specialize t to a.
The sites stay root-active. Now cut the marked calls as in §4
at a common depth k. Abstract the full lists of outside binders
at the sites to get slots Dᵢ(x). Replace the sites in the exterior
by distinct variables applied to those binder lists to get B.
There is no other x. As in [the free-label test](cover-test.md#4-testing-the-free-label),

    Fᵏ x =β B(D(x)),       cᵢ = Dᵢ(V) =β λy₁…yₐ.Aᵢ(y).

Each restored Aᵢ is root-active, since at V the cut terms restore
the actual calls up to β. Thus each cᵢ is closed unsolvable. We
have yet to prove anything about activity of the bodies with x free.

For a fixed slot i take H(z) = Dᵢ(z) y₁…yₐ with fresh neutral
names. Use independent lists v,w in

    R(v,w) = H(M(B(v),B(w))).

R(c,c) is active since B(c) =β V. By (1), R(v,c) and R(c,v) agree
on Head, both agreeing with H(Fᵖ(B(v))). If R had a variable head,
a neutral would persist in R(c,c). A list variable would remain
free on one partial filling and apply a closed unsolvable to
arguments on the other. The latter cannot reach a variable head,
even with open arguments, by [the arity argument](../../formal/FrontierResearch/HiddenDemand/Arity.lean).
Both alternatives are impossible.

Thus R itself is active. A lambda would persist at c,c and a
variable was just excluded. At a permanent application L N the
zero L has no variable head either. Its weak head calculation
therefore cannot acquire a lambda on filling. Otherwise it would
first expose a variable head in L before filling. Hence this
display too would persist at c,c, a contradiction.

Substitute v = D(x), w = c. By stability and (1),

    H(Fᵖ(B(D(x)))) =β H(F^(p+k) x)

is active. This exposes the body under exactly the original
binders, without η. Applying the result in every slot of B gives
a covered presentation of F^(p+2k) x. The exponent is positive.
If there are no slots the exterior is already independent of x.
This proves part 2.

## 6. The remaining count

If no positive power is covered, taking for example all Church
numerals as inputs of λt.U(t) gives countably many inequivalent
fixed points. This is the largest possible count by finite syntax.

Otherwise take a covered power n. The [transfer under binders](guards-under-binders.md#1-statement)
gives maps between single terms and tuples and a tuple operator
T, with L = 2n−1 and the following open equations. Here B,D
denote the maps of that transfer, separate from the slots in §5.

    F B =β B T,       T D =β D F,       B D =β Fᴸ,       D B =β Tᴸ.

D and B therefore give mutually inverse maps on **all** closed
fixed classes. The [root-active version](cover-test.md#5-consequences-and-limits)
keeps the bodies of D root-active. To recall the last step, at
independent variables each T row after its prescribed lambda list
either has no weak head normal form or leads with a tuple variable
at exactly its prescribed arity. Restoration by D excludes a
lambda or a local head, too few arguments leaving a lambda, and
too many giving a permanent application. A row without weak head
normal form must already be root-active. A permanent application
would persist after restoration as in §5. A chain of L leading
calls is impossible by D B =β Tᴸ since it would retain a variable
head. Replace just these leading occurrences in acyclic order,
keeping the full abstractions and leaving their arguments intact.
By induction the fixed equations are equivalent and all resulting
bodies are root-active at independent variables.

The empty tuple has one solution. In the remaining systems even
solutions agreeing on every finite observation count separately
when they differ by β. For instance the equation v =β Ω v has a permanent outer
application. Here the remaining bodies have no such visible
application in any reduct.
Neither the comparison nor the transfer gives a count for them.
