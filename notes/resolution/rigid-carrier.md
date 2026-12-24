# Preserving the whole fixed set inside the solutions of one elementary operator

24 December 2026. #149. Starting draft 6743e49.
Motivated by the independent fourth-round study of equality on the fixed
promise, §7.2, on isolation of Curry's fixed-point combinator.

## Question and test

For the fixed operator B = λx k.k x, can one encode the fixed
set of *any* closed F in the fixed set of B in such a way that
no closed family of solutions passes from outside the encoding
to inside? The same question for higher periods matters,
because a coding that only works on selected inputs would
still have to exclude all other terms. The proposed route
to infinitude is to study components of a single fixed set
using demand and masks. One would still need a dichotomy
for the whole encoded set, not just for each component.

Use a self-application emitting a B and updating the trailing
state x to F x. A first design leaves the update itself
untested as a subtree, so supplying another program there
can keep all finite views. Require *every* part of the driver
to be tested by head evaluation at a bounded distance beyond
a turn. Force all the tests before the last operand is
consumed and make the result an immediate binder. This is
for exact comparison of arbitrary states. Test the coverage
of every address of the finite program independently and check
the mask and cancellation in temporary Lean. Compare this with
a calculation using a free operator in place of B.

**Strengthening to test.** Put all the program information in
the normal right half of the self-application. Can two different
program texts ever yield the same solution? Colour just the first
binder of each copy of this half. Its residuals cannot be created
from nothing, and a masked projection should tell whether some
residual has to be demanded in an arbitrary reduct. This would
allow one to separate even programs computing the same operation.

## 1. Result

Use ordinary finite terms modulo beta throughout. Write

    [v] = λb.b v      (b fresh),          B = λx.[x].

Call a closed term productive here if one can expose arbitrarily
many successive layers λb.b(…) in its unique child, always
working under the binders. The rest of the term may still
depend on the exposed variables. In particular every periodic
point of B is productive. No test of a finite approximation
stands for beta equality.

On productive classes put an edge between any two values of
one closed unary lambda program taking **all** closed arguments
to productive terms. Components use finite paths. This definition
mentions no auxiliary program or code. A family on just two
inputs would make the graph complete.

**Theorem.** For any closed F there are effectively infinitely
many pairwise disjoint components of this graph, each with
exactly as many B-fixed classes as F has closed fixed classes.
In fact all positive return times are preserved simultaneously
with the orientation of cycles reversed. The equality of
counts holds for the **whole intersection of the component
with Fix(B)**. Each such component is c.e. on spellings and
any two or any finite list of its points fit in one productive
family. For a fixed positive d, the graph on the Bᵈ-fixed
points in the component, using families required to be Bᵈ-fixed
throughout, is isomorphic to the analogous graph for Fᵈ.

This includes e.g. components containing one B-fixed class
and ones containing countably infinitely many. A finite answer
larger than one would give whole productive components with
that many B-fixed classes, all isolated among B-fixed families
even though one productive family joins them. No claim is
made that an arbitrary component has such an encoding.
The productive component, not the whole solution set of B,
carries the count.

Compare [C010](../../research/claims/C010.md) for the injection
used below, and the 17 December work on
[isolated individual cycles](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/return-components.md)
and on
[advancing a final state](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/closed-choices.md#carrying-an-argument-around-the-recursion).
Here both the isolation of the whole encoding and the arbitrary
state update must work at once, with a fixed ambient equation.

## 2. A driver that has to read its own text

First use any closed G. Choose a binary application tree E on
letters s,k,i evaluating to G modulo beta at the corresponding
ordinary combinators S,K,I. Standard bracket abstraction
suffices. Put

    S = λa b c.a c (b c),     K = λa b.a,      I = λa.a,
    P(s,k,i) = s i i i (k i i),
    Q = λs k i.P(s,k,i) E,
    A = Q S K I,
    D = λd r.(r I I I I I I I I I) (r d d r Q S K I),
    R = λu v r q s k i.
          q I I I P(s,k,i) (λx b.b (u v r (q s k i x))),
    T(x) = D D R x.

Here P is textual expansion, and in Q even the leaves of E
are variables. Applications associate left. D, R, Q are closed
normal forms. P(S,K,I) reduces to I, so A = G. Arbitrary
iteration of the padding E ↦ P(s,k,i) E gives distinct texts
for the same update.

In weak head order D D R first runs R on **nine** copies of I.
This gives I. The remaining call R D D R Q S K I runs Q I I I,
which gives I, and P(S,K,I), which gives I. Thus the operator,
before taking its state, reaches

    λx b.b (D D R (Q S K I x)).

One more head step consumes x, giving an immediate abstraction,

    T(x) →* [T(A x)].                                                  (1)

These steps do not enter the state. With Δ denoting complete
development of the initial redexes, the following spellings
are cofinal among all reducts of T(x),

    [ ]ᵏ T(xₖ),       x₀ = x,      xₖ₊₁ = A (Δ xₖ).                    (2)

Indeed the only redex outside the state at a displayed stage
is D D. One turn therefore factors through a complete
development, including inside the state. For a competing path
of n parallel steps, the first step reaches the development in
at most one more parallel step by the triangle. Project the
remaining n−1 steps over that step and over the rest of the
turn by parallel diamonds. They now start at the next stage
and end at a reduct of the competing endpoint. Induct on n.
The same reasoning applies under already announced binders
and with x depending on their variables.

### Demand check

Follow ordinary head evaluation to the first λb.b(…), then
continue to its one child and so on. Equivalently use a
call-by-name machine with closures, opening the output binders
with fresh neutral variables. An address is demanded if
replacing the subtree there by a fresh stuck head stops this
trace at that head. This tests an occurrence in the **original
text**, including when there are many copies later.

Every address of T(x) except the entire last operand and
its interior is demanded **before the fourth answer**.

* In an application tree with all leaves I, head reduction
  to I uses every node. In fact to use the result on a
  continuation it runs the left subtree to I, hands it the
  right subtree, then uses that entire subtree. Induct on
  the tree. Each copy of I so used also needs its body.
* The run of R on nine I's uses every address of the text
  of R. After the seven initial arguments, the q test and
  the P test are such trees, then x,b get the last two I's.
  What remains is again such a tree, including the state
  update. Thus it also uses every one of the nine actual
  arguments. This is the reason for running the dummy call.
* In the real run the Q test does the same for every address
  of Q, even of E, whatever the behavior of A. In P(S,K,I)
  the subexpression S I I I uses both arms, then K I I
  returns its first I and that I is used. This uses every
  node of the actual S and K, and the actual final I is
  needed. K discarding an argument here is harmless. The
  occurrence of i in the text of R in that position was
  tested in the dummy run.
* In the first D these checks leave the three argument
  occurrences d,d,r of the real call to account for. They
  become the next D,D,R. At the next turn the first d
  and r are used. The second d supplies the next right
  half, which becomes the left half one turn later. Thus
  the root of each supplied half is reached. The original
  right D first acts as an operator one turn later than
  the original left D. Its own second d is therefore
  needed by the fourth turn. The intervening application
  nodes are on the same operator spines.

The bound says there are at most three earlier answers when
a damaged address is reached. For several replaced disjoint
addresses take the first one reached on the intact computation.
A head Ω with any further arguments cannot supply a binder
or a variable head. The failed trace rules out productivity
by head standardization. The same test applies to a prefix
of already announced binders followed by the driver. Entries
of that prefix outside its hole are themselves demanded.

## 3. Exact equality and periods

For terms of the same context, even open,

    T(x) = T(y)   iff   ∃n ≥ 0. Gⁿ x = Gⁿ y.                           (3)

For necessity take a common reduct. Factor each reduction
as weak head steps followed by internal reductions to the
exact endpoint. Up to consumption of the last operand every
stop is an application with that operand still last. Internal
steps preserve the application and only reduce that operand.
After consumption the only stop is the immediate binder of
(1). The body has a rigid variable head, so the endpoint is
the box of a reduct of T(A x), and likewise on the other
side. Two pending stops give x = y, the mixed case is
impossible, and two boxes give a strict subjoin on the new
states. The opened binder is fresh for both tails and no
reduction can introduce it there. Induct on endpoint size.
Sufficiency follows by unfolding (1) n times.

Since boxes cancel under beta by confluence, for d positive,

    Bᵈ T(x) = T(x)   iff   ∃n ≥ 0. Gⁿ x = Gⁿ⁺ᵈ x.                      (4)

Indeed compare Bᵈ T(x) to Bᵈ T(Aᵈ x). In particular when G
is injective on closed classes the right side for closed x
means exactly Gᵈ x = x. The orientation in (1) gives B T(G x)
= T(x), so B acts by the predecessor, not the successor.

## 4. A whole productive component

Write C(Q) for the classes of all closed terms of the form

    λb₁.b₁(…λbₖ.bₖ(T(w))…),               k ≥ 0,                         (5)

where w can use **all** the b's. A prefix with dependent
tail will be written out as in (5), since boxes in (1)
ordinarily have a fresh binder. These classes are c.e.
by syntax enumeration and convertibility search. By (1)
there is no productivity condition at all on w. By
unfolding choose the same k for any finite list. Use a
fresh selector z on their w's **inside** the binders.
Abstract z. Every closed choice, including divergence, still
gives (5), and selectors give the list. Hence this set is
contained in one component.

**No incoming edge.** Suppose H a lies in C(Q) for some
closed a and H Ω is productive. In fact H z at a fresh z
reduces to a spelling (5), now allowing z also in w.

Take a common reduct with (5), and continue to a cofinal
stage (2) inside that prefix. This gives a reduction of
H a to a literal spelling (5). Lift this reduction to H z.
The open endpoint matches the literal spelling except for
disjoint holes, each replaced in the open endpoint by a
z-headed application spine (possibly just z). Indeed an
internal reduction in a hole need not be followed at all.
If it supplies a lambda which consumes an external argument,
enlarge the hole over the application. An ordinary exterior
step copies, erases and substitutes into the holes in
the usual way. Substitution cannot change a z head. This
is the [mask projection](../../formal/FrontierResearch/BohmView.lean)
with the open side of the relation first.

If any hole were outside the last state, the demand check
would fail on filling z by Ω. This would give a reduct
of H Ω failing productivity. Exposed finite prefixes
persist under reduction, so confluence forbids this.
Consequently all the holes lie inside w. This proves
the open statement, hence all values of H lie in C(Q).
Induction along edges proves equality with the component.

**Return times and simultaneous recovery.** Let G be injective
on closed classes. Suppose a term Y of (5) satisfies Bᵈ Y = Y.
Unfold the latter equality to Bᵐ Y = Y for a multiple m of d
with m ≥ k. Compare the k outer layers of (5) with those of
Bᵐ Y by confluence, retaining the variables. One gets

    T(w) = Bᵐ⁻ᵏ Y

under the variables b₁,…,bₖ. Substitute I for each b to
obtain a closed state v. Thus T(v) is d-periodic. By (4)
so is v under G. It follows that Y = Bᵏ T(v) = T(Gᵐ⁻ᵏ v).
All d-periodic states are indeed represented and (3)
gives uniqueness. No condition on open injectivity is used.

For an entire family H from the preceding proof **the same
expression w(z,b₁,…,bₖ) works simultaneously**. For fixed d
take the same m. Thus one closed expression yields the
unique recovered state on every d-periodic value of H, with
no assertion at other parameters. In particular at d = 1
the exponent can be zero. For an edge among d-periodic
points the recovered family consists of d-periodic points,
and conversely applying T to a family works. This proves
the graph assertion for G. The recovery depends on the
given family. It is not a lambda decoder acting on a bare
T(v) for arbitrary v.

**Returning to F.** Take for G the closed injective lift
of C010. Its first projection gives a bijection on periodic
points commuting with the action and preserving all positive
return times. On the period-d promise a closed section is

    u ↦ ⟨u, Θ (λt.right(Gᵈ ⟨u,t⟩))⟩,

where Θ is any fixed-point combinator. Indeed G always
returns a pair and the first component after d steps is
Fᵈ u. The second is the chosen fixed point, so this is a
lift. Uniqueness among all periodic lifts is C010. Thus
the projection and section transport the required families.

## 5. Different texts give different components

Two padded trees, even computing the same operation, cannot
give overlapping components unless their **syntax** agrees.
This needs an argument about actual reducts. A state can
itself contain any number of copies of either text, even
produce them during reduction.

Mark just the first binder of both D's in T(x), with a
colour copied and erased by substitution and consumed on
contraction. Mark nothing inside x. The usual beta triangle
holds with these marks, since a root contraction ignores
the consumed colour and all other colours follow the
surviving nodes. Thus (2) is also cofinal with the colours,
and at every stage both D's have their first binder marked.
Indeed the two new halves come from the old right half.
Every surviving mark still heads a literal D, since D is
closed and normal.

In **every** reduct V of T(x), with colours inherited along
any one reduction, replacing all the marked abstractions by
Ω prevents productivity. To prove this, use coloured
cofinality to reduce V onward to a stage (2). Replace
each marked abstraction in V by z and lift this continuation
as in §4. In addition every marked binder on the target
side must still be covered by a hole. This follows by the
same projection, allowing a matching lambda outside a hole
only for an unmarked binder. In particular a hole covers
the root of the marked left D of (2) or an ancestor of
that root. The demand check proves the assertion. This
argument applies with an already announced prefix and
dependent state as well.

Suppose two components overlap. By §4 we can take T(I)
for the first text and reduce it to a literal (5) for
the second text, using a common reduct then (2) for the
second text. At least one of the marked abstractions of
the first text must be **outside** the state of this
spelling, since arbitrary state replacement there still
permits productivity. Thus its closed normal D must occur
in the fixed part of the second spelling. No abstraction
of the outer prefix can be it, by its variable-headed body.
Inside the driver, R has seven leading lambdas, its proper
nonconstant lambda suffixes have free variables, and Q
has three leading lambdas and no inner ones. The remaining
fixed closed abstractions apart from D itself are I,S,K.
None is the two-argument D with the indicated body. This
forces agreement of D, hence of Q and the tree. The
padding in §2 proves the promised infinitude of components.

## 6. The same count on genuine fixed-point combinators

Now take G = F directly. The use of injectivity in §4 is
convenient for **uniform** recovery on an entire family.
For recovering individual fixed points it is unnecessary.
In (4) if some iterate is fixed, (1) identifies the original
output with the output at that fixed state. Distinct fixed
states always separate by (3). For period d take a further
iterate to make the total exponent divisible by d.

Change just R, writing

    R* = λu v r q s k i.
           q I I I P(s,k,i) (λf x.f (u v r f (q s k i x))),
    T_f(x) = D D R* f x.

Use f free. For this section consider the graph of closed
programs Y for which Y f exposes arbitrarily many successive
unary f heads. As before edges use families of such programs
on **every** closed input. Equality on the vertices is beta.
The equation for a genuine fixed-point combinator is

    Y f = f (Y f)               with f free.

For the additional count identify two such combinators when
their values are beta equal at every closed input, i.e. just
pointwise agreement. No omega rule is used to infer beta equality.

**Result.** For each padded tree the corresponding component
consists exactly of programs with

    Y f = fᵏ (T_f(w(f)))                                                (6)

for some k ≥ 0 and state possibly using f. On **all** genuine
fixed-point combinators in this component, the number of
pointwise agreement classes is exactly the original closed
fixed count of F. The count obtained by testing at **just Ω**
is also that count. If the count is finite, the two relations
coincide there.

Here are the changes in the proof.

1. The dummy R* call still takes nine I's, now using I also
   for f. The true f is demanded at the first displayed head,
   and its use for the next turn is tested in the dummy run.
   The rest of the demand proof, (2), and the colour proof
   apply with an f head replacing a box. To combine several
   spellings of (6), abstract f after inserting the selector.
   A closed Y exposing even one f head on application to a
   fresh f has a lambda reduct. Weak head evaluation of Y f
   must first expose a lambda on the closed left. Thus the
   equality on application here gives equality to the
   corresponding abstraction by ordinary beta.
2. The operator D D R* f reaches a binder which on argument
   x immediately returns f (T_f(A x)). Two exposed stops
   strip the rigid f. A pending stop cannot agree with an
   exposed one. Its left subterm can still reach a lambda
   by confluence, whereas the exposed left is f. This gives
   (3) and (4) with f instead of B. The same argument applies
   at literal Ω, whose only reduct is itself and which cannot
   supply a lambda. At Ω include its harmless self-step in
   complete developments. Descent through f has no hidden
   binder.
3. Consequently the genuine combinators in (6) correspond
   **bijectively** to the one-variable open solutions
   F v(f) = v(f). In fact cancel k f heads using the genuine
   equation, apply (4), then go to a fixed iterate. The
   combinator is λf.T_f(v(f)), with uniqueness by (3).
   Conversely (1) in its new form gives the genuine equation.
   At Ω the image consists exactly of T_Ω(u) for closed fixed
   states u, in bijection by (3). Each u is realized by the
   constant state. If the closed fixed set is finite, v(t)
   for closed t is a singleton by the finite-range theorem
   for closed lambda programs. Hence agreement at Ω implies
   agreement everywhere on closed arguments. If the closed
   fixed set is infinite, the Ω test already gives infinitely
   many distinctions and all sets of terms are countable.

**A single specialization also detects the component on the
productive promise.** In (6) replace the equation by

    Y Ω = Ωᵏ (T_Ω(v))                     for some closed v.

This is equivalent for productive Y. Only necessity of the open
form needs proof. Reduce Y Ω to a cofinal spelling on the
right. Lift the reduction to Y f by keeping every original
f position distinct from literal occurrences of Ω. An inserted
Ω cannot supply a binder, and internal steps there change
nothing. Thus in the endpoint only literal Ω subterms might
be f. Outside the state the only such subterms are the k
prefix heads and the operator argument to the driver. **All**
of these must be f, since a literal Ω at any of them would
stop the open trace. This gives (6) and shows that equality
at Ω from another productive program cannot enter the
component from outside.

As a second specialization, (3) also holds for T_B. The
extra stop B (T_B(A x)) between consuming x and displaying
the binder contributes one case. Two such stops compare
their operands by strict subjoin. Its left B cannot agree
with an earlier pending left. At a fresh y that agreement
would give [T_B(A y)] = [y], impossible since T_B(A y)
can expose a binder. The mixed cases with an exposed
binder are impossible as before. Thus B also distinguishes
all the constant fixed states. The open combinators may
nevertheless be different when all closed tests agree,
as the open solutions of
[A140](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/open-fixed-equations.md)
illustrate under the finite nonunique hypothesis.

## 7. Evidence, limits and next question

Ordinary proofs above. The original observation motivating
the question was §7.2 of the local report on decidability
on fixed sets, fourth round, SHA-256
`592b91598984033eaa48097c6d58c144617eb71271e38610e3f01b54df0b9334`.
It concerns a particular fixed-point combinator. The argument
here for general components uses no decidability conclusion.

On the tree based on 6743e49, run
`python3.12 experiments/resolution/rigid_carrier.py`.
For each of three versions, on each of 69 trees (including
repetitions), cut each literal address separately using a
closure machine. Counts by number of earlier answers before
that cut was demanded, excluding the trailing state, are

    direct       8950  5362  207  69
    free         9226  5362  207  69
    at B         9433  5431  207  69

No misses. The state cut still gave four answers. This
bounded test is evidence for the design, not a proof over
all trees or all terms.

Two temporary Lean 4.33.1 tests from formal/ with
`lake env lean --stdin` passed. No added axiom or placeholder.

* Driver.lean, SHA-256
  `ed7cf252fd2dd25da0bc50ea4cb26eb47cd538f1f1905edce6fdb75a6c5035c1`,
  checks the hard direction of (3) in the actual term model
  given the weak head path and immediate box substitution
  law, including factorization at arbitrary endpoints and
  descent through the fresh binder. It does not derive the
  path of this particular driver.
* TaggedMask.lean, SHA-256
  `838e0feb0f6ce0c99511ad76102beeaa73576519ef7e44d95a081c2a43917d49`,
  checks triangle and the strengthened one-parallel-step
  mask projection with decorated syntax, with the initial
  cut and the exclusion of an exposed marked binder. It
  does not formalize the demand argument.

**Still open.** There is no dichotomy proof for the number
of B-fixed classes in one component. The ambient operator B
has infinitely many solutions, and a restriction to a
component alone cannot give a finite example for TLCA 25.
A concrete next question is whether traversing the component
using arbitrary productive intermediates can be made to
preserve pointwise agreement testing on the genuine
combinators by a computability argument. Even a promised
algorithm distinguishing two possible fixed answers within
one component need have no specified behavior on productive
non-solutions.
