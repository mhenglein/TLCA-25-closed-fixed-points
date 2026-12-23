# A link that uses equality after evaluating a controller

23 December 2026. #150. Base 24b0c9c. Work in pure beta. The starting
point is [Protected evaluations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/protected-evaluations.md).
An open fixedness proof yields two classes *after* one evaluation.
What prevents using a second set of links, available before evaluation,
to make the evaluation injective on the open fixed classes? A single
positive certificate gives an accurate cost for returning to the
default, even if the input has an arbitrarily bad fixedness proof.

Test this for an open counter, then for several different evaluations
and nonuniform activating programs. The first possible failure is
a shortest display coming from a link at which an earlier payment
cannot be reused. For a solution one must give the same actual
operator both coverage of all closed inputs and separation. To test
an implication about prices it suffices to isolate the exact
inequalities, including which quantities are controlled by each
submitted proof.

## First test and a stronger variant

Consider open solutions of x(z) = B_z[x(z)]. These are exactly the
solutions of the closed operator H X = λz.B_z[X z], via application
to z and abstraction. Each H fixed point reduces to an abstraction,
so this uses no eta. Permit the positive test x(v) = S(v) for
*some* closed normal v selected by the trial. A second trial may use
an entirely incompatible value. More generally, permit a finite
chain of comparisons, changing the value at every step. Can this
identify all the unwanted open solutions with S?

The test for Lean is the underlying transfer. A short display at any
one value should be replayable at any other, with no price paid for
the switch. Use the actual parallel beta relation for each comparison.
Check that a descent excludes every finite threshold if every
instruction has a chain below its own padding and all switches happen
below threshold. This would exclude finite count for *positive links
alone*. With additional guarded links one must find what can start
the descent beyond the first such link.

## The pointwise operator with an open program in every print

Here is an obstruction. One can give *every* finite path of
specialized equalities to the default its own link, without any
restriction on which normal values occur along a path. This makes
the fiber over the default a singleton at **each** normal value.
The same is true of countably many pairwise distinct protected
classes. These survive before and after each evaluation.
Moreover, the display depths on this promise are exactly independent
of the value. With an additional finite proof graph we can allow
arbitrary local comparison costs with payments on cycles as below.
The infinite count persists. This only rules out this particular
way to import a restricted finite count. All theorems below are
ordinary beta arguments, conditional only on the indicated local
display and compiler lemmas, with a separate Lean test.

Use the formulas of Protected evaluations §§1–3, recalled here to
specify the changes. Names in the formulas are arbitrary fresh
binders at each insertion. Put I = λx.x, K = λx y.x, K' = λx y.y,
J = λx y.x y, C = λx y v.x v (y v). At free p,q and a local a use

    t₀ = λh.h I               tⱼ₊₁ = s(tⱼ)           s(t) = λh.t h I
    G(t) = q p q a t          L(t,u,v) = p p q a t (a u) v
    B[u] = λa.L(t₀,u,G(t₀))
    Vχ(t) = B¹⁰[t I Tχ t I z]
    f_z = λp q a t w v.p p q a t (a V_K(t)) ((p p q a (s(t)) w (G(s(t)))) v)
    g_z = λp q a t.L(s(t),V_K'(t),G(s(t))) G(t).

Here B_z denotes B installed with these two generators. The z at the
end of the inside of Vχ is the actual parameter. Tχ is a closed
normal program, fixed separately for each side. In particular at
free t both generators are normal even after substituting any closed
normal v for z. Let

    H X = λz.B_z[X z]                S(z) = A_z A_z I
    A_z = λl v.B_z[l l v]           S(z) →² B_z[S(z)].

Take any closed normal value for the parameter, or leave z free.
Other names under enclosing binders stay free when we study a
payload. A vertex x is a finite expression in at most z with an
open proof x(z) = B_z[x(z)]. Thus S is a vertex. Throughout the
note equality on terms is beta conversion. We permit alpha
renaming. An open spelling is an arbitrary term proved equal to a
vertex, including with extra names free.

### Instructions

A trial gives a finite path of vertices x₀,…,xₘ ending in S
and on edge l an arbitrary closed normal vₗ with a join

    xₗ(vₗ) →* Wₗ ←* xₗ₊₁(vₗ).

Closed normal arguments already include all normal booleans and
numerals. Use the two ends of the path for the two inputs.

In the rule with S as endpoint take cᵢ to be the number of parallel
rounds on the forward arm as written. Single steps suffice. At
address j choose N ≥ 10+j+∑ cᵢ and use x₀ and S, in that order.
The back and both sides of any failed trial may use S with padding
10+j. Every path to S is offered. In the proof graph version use
its stated bound in place of the sum.

At t=tⱼ the term t I Tχ t reduces to the normal guarded code
λi.Ŷ of Y = λk.B_kᴺ[x(k)] for the specified input x. Here the hat
replaces application u v recursively by i û v̂. These programs
are available exactly as in
[Nested cuts §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/nested-cuts.md#5-a-computable-test-for-the-threshold).
The only argument needed for Tχ is t, since from the two program
indices the installed generators can be written down as syntax.
Use the sentinel conversion for the index, a forward interpreter
and a t I guard on applications under the input binder of Tχ.
The simultaneous recursion on program indices need only compute
syntax and check finite proof transcripts on it. It does not have
to run H. Following the normalization, two rounds suffice to
supply I and erase the guards. One further round supplies the
parameter. Thus the raw end reduces to B_z^(10+N)[x(z)] with
literal templates. In particular the raw end equals x(z) openly.
The opposite expansions of the two ends identify the two input
vertices openly. For the version with S, every print now equals S
*before* any separation argument.

## The local display calculation

Let R compile λk x.B_k[x] to SKI as in Protected evaluations.
Write E = C I I I (K I I) as a combinator expression and let
Qᵢ be the normal four-argument Church tree for E^(i+1) R, i ≥ 0,
where the power iterates application of E. Set

    D = λr q k.q J I I I (q J C K I k (r r q k))
    Pᵢ(v) = D D Qᵢ v.

At any v under consideration the only step is at D D. The two
traversals give Pᵢ(v) →* B_v[Pᵢ(v)] retaining the last argument.
Thus Pᵢ(z) is a vertex. The codes Qᵢ are pairwise different normal
forms. Work with one fixed target index i. Write δ_v(y) for the
least number of nested finished fields in a reduction from y down
any one choice of wrappers ending in literal Pᵢ(v), allowing zero
and infinity. Each chosen wrapper is the whole application a u
to a payload. There is no charge for the number of expansions
within one field. Let h be the minimum δ of a raw end over all
addresses, sides and parameter values, including the free value.
Use the literal successor expressions. Normalizing the indices can
only restrict the available paths.

We give the local checks since the change of program matters.
Only the list installation uses this code. In particular no
assumption about the behavior of an arbitrary vertex on a
controller argument goes into the proof.

1. The finished-field reading and the early cuts still hold.
   A stage has six operands. A terminal has four. To expose a
   stage take complete six-step head blocks. Each puts the former
   front in a new first child and installs a front print. The
   terminal adds a last child carrying a back print. At a stop
   a wrapper is permanent, and each former wrapper is carried
   once. Indices normalize to the spine numerals. In particular
   every payload of a finished presentation of an open spelling
   is an open spelling, by completing a join to its specified
   field. A new one comes from an openly fixed raw end and the
   old one comes from the vertex. Only the fact that **every**
   print is an open vertex matters here. This gives arbitrarily
   many guaranteed levels without uniqueness of any slot.

2. At a field B_u[b] = B_z[b'] with z free, u reduces to z. Finish
   a join on the z side. At the six-argument stop f_u must reduce
   to f_z. The final parameter in the subterm t I Tχ t I u of
   f_u is exposed as a bare operand under a neutral t even if u
   is arbitrary. No surrounding redex in f_u can change it.
   Thus the controller recovery used for the four-activation
   root reflection of Protected evaluations §3 holds here too.
   In particular, for an open spelling y,

       y(v) →* Pᵢ(v)    implies    y(z) →* Pᵢ(z).                 (1)

   Here and below y(v) denotes literal substitution. To recall
   the reason, the open path to the field binder also serves
   after substitution. An earlier stop for the call must have
   three operands, and a discrepancy in the tests against D,D,Qᵢ
   can only be masked by a z-headed subterm. The first traversal
   demands every tree node and the second leading E tests the
   supplied J,C,K,I. The parameter going to the field must
   reduce to z by the generator check. A damaged bare occurrence
   of a locally bound k cannot be repaired by a closed v. Follow
   the remaining recursive argument through the next three
   activations, first testing the operator r, then the operand r
   in operator position, including the initially passive D. Each
   field allows this continuation since all its payloads have
   the same guarantee. This uses exactly the terminal, the order
   of the two traversals and the local head tests in that lemma.
   It would not be justified by the fact that v is normal alone.

3. A parallel round can increase a display depth by at most one.
   Project across the display, completing the exteriors. The only
   possible step at the terminal is its self-application, which
   the prescribed opening completes with one new choice. A
   simultaneous normalization of disjoint normalizable pieces
   adds at most three by Protected evaluations §4, using the
   same D,D,Qᵢ and normal last argument. The box calculation there
   only uses the prescribed opening at this gate and persistence
   of the old wrapper. The normal generators, arities and literal
   independent programs above leave these hypotheses unchanged.
   Consequently if y reaches a join with y' in c rounds on the
   y arm, δ_v(y') ≤ δ_v(y)+c. This uses the same v throughout.

4. **Switch.** If y is an open spelling and δ_v(y(v)) = d with
   d+3 < h, then y(z) has a display of depth d. Therefore
   δ_w(y(w)) ≤ d at *every* w. The root case is (1). For a
   positive depth use the early cuts of Nested cuts §4 at a
   specified finished presentation of y, made with z free.
   They remain valid on substitution. The binder and the
   permanently binderless stage and tail spines survive. The
   component normalizations go to normal generators and indices
   and do not enter the early wrappers. The cuts give either an
   early payload with depth d−1 or a fresh raw end with depth
   at most d+2. Indeed the competing display follows an early
   wrapper before normalization if the selected wrapper carries
   its mark afterwards. Otherwise pay at most three for that
   normalization and subtract the first choice. The fresh case
   contradicts the threshold. In the old case apply induction
   at the early open payload, then prepend the independent open
   completions of the exterior. Specialize that whole display.
   The parameter again has normal syntax in the generators and
   the terminal. The argument does not require the two values
   to have any common instance.

Finally δ_v(S(v)) ≥ h+1. The two head steps on S(v) expose a
binder. The earlier stops have respectively two and one operand,
so cannot give Pᵢ(v). At the binder the first choice is the old S
with a shorter display or some raw with depth at least h.

## Paying for the entire path

Suppose h finite and take a minimizing raw. A departure from the
first ten literal layers via a fresh print would give at least h+1.
Normalize only t I Tχ t in the inside of Vχ. This adds at most
three choices. The two rounds on the guarded code and one on the
argument add at most three more. Thus the literal B_vᴺ[x(v)]
has a display at depth at most h−4. At any first departure in this
power there would again be a fresh print with a display shorter
than h. Consequently

    δ_v(x(v)) + N + 4 ≤ h.                                         (2)

The special S case cannot minimize. At a path trial apply the
switch at x₀, use the comparison at v₀ and repeat. At vertex l the
bound is h−4−N plus the costs paid up to this vertex. Even at the
last vertex this is strictly less than h−3. But the last vertex is
S. This proves h infinite. The argument works independently at
*each* target i, with one and the same print program.

### Exact consequences

* Every x(v) = S(v) on the promise gives x(z) = S(z), by the
  one-edge trial. Conversely the open equality specializes.
  This includes any closed value normalizing to v, by confluence.
* For every open spelling y the whole set of depths displaying
  Pᵢ is the same openly and at every normal value. Apply the
  switch with infinite threshold, and use that one can always add
  a level at a terminal.
* For a vertex x, x(v) = Pᵢ(v) holds exactly when x(z) = Pᵢ(z).
  Indeed a join with Pᵢ(v) can be continued by the cofinal canonical
  openings to a display. For cofinality each opening extends a
  complete development, and in the exteriors one can extend a
  complete development by completing the blocks, retaining the
  wrappers. The display lifts openly. Read each of its chosen
  payloads by a join to the specified unfolding of the current
  vertex. One obtains a spelling of that vertex or of a print.
  The latter equals S, which has no display even after advancing
  its spelling by an arbitrary finite conversion, by item 3 of
  the local calculation. So the final Pᵢ(z) equals x(z).

Here is a check that distinct indices give distinct classes,
since a display need not have depth zero. Suppose Pⱼ(v) has
a display to Pᵢ(v). At the final terminal mark occurrences of
D D descended by successive recursive calls from the initial
one, retaining copies. For the argument we mark from the source,
including through partial activations. A marked contraction
creates its recursive successor D D under the two waiting
binders. All other steps transport whole marks. Choose n greater
than the displayed depth d and all the generations in this path.
In generation g replace the marked self-application by L_(n−g),
where, with c fresh,

    L₀ = c,       L_(r+1) = λq k.q J I I I (q J C K I k (Lᵣ q k)).

Each marked step becomes identity and all other steps replay.
The translated source also reaches B_vⁿ[c Qⱼ v]. Its chosen
path to c has to follow the displayed wrappers of the translated
target for d choices. Indeed marks cannot be in a normal
generator, index, code, half or last argument, nor on the
six- or four-argument generator heads, whose initial binders
differ from D. Thus the exterior still has the prescribed shape.
In a completed comparison the c path cannot switch to any other
wrapper. Such a wrapper in the displayed field, on restoring
D D for c, has a payload equal to S, unless it already represented
the vertex. There is only one non-S slot, by joining the field
back to the literal layer and retaining all wrappers. The
designated slot is non-S since it has a display. Every Lᵣ
restores to D D up to beta. Also no newly printed payload with
no c can meet a power with c, since that name persists down
old slots. If the terminal is unmarked the power with c cannot
match the closed terminal at all. If marked in generation g
compare powers n−d and n−g on the respective neutrals. Follow
the only c until the shorter power ends. A neutral with head c
cannot have a binder reduct, so g=d and the neutral operands
give Qᵢ=Qⱼ. Normality gives i=j. This is the completed-join
argument of Protected evaluations §2 with S in place of its
nonfixed stalls.

It follows that H and also each specialized operator λx.B_v[x]
have countably infinitely many closed fixed classes. This
conclusion needs no assertion that the specialized classes all
lift.

## A finite graph instead of a path

Here is a stronger admissible rule. A finite directed graph has
vertices as above, each with a natural budget b and rank r. At
a vertex X other than an S sink prescribe one normal value v,
a target and a join from X(v) to that target with c parallel
rounds on the X arm, c ≤ b(X). The target can be

    B_vᵗ[Y(v)]                                                     (3)

with an edge to Y. Require c+b(Y) ≤ t+b(X), and in case of
equality require r(Y) < r(X). This includes t=0 and the path
rule, with budgets of remaining cost and ranks of remaining
length. Use padding N ≥ 10+j+b(start). A cycle of (3) is
permitted, even with no exit, if the total t along it strictly
exceeds the total c, assigning budgets to cover the maximal
deficit and each individual comparison. For example take
b(X) the maximum over walks from X of the total c−t plus
the final vertex cost (zero at sinks), allowing length zero.
Strict cycle savings make this a finite maximum attained on
a simple walk. Give ranks by longest remaining paths along
tight edges. The tight graph is acyclic by strict savings.

At finite h use (2). Given depth d at X with d+b(X)+3 < h,
switch values and perform the comparison. The target has a
display of depth at most d+c. Every literal choice in (3) is
forced, so the successor gets d' ≤ d+c−t. The pair

    ( d + b(X), r(X) )

decreases strictly in lexicographic order, preserving the
threshold. There is no such hit at a sink. Thus cycles cannot
provide cheap displays either. Use S as the other input of
each link. The preceding conclusions are unchanged.

The same proof permits a finite tree of finished fields for a
target, all of whose displayed payloads continue in the tree or
are literal Y(v) for named successor vertices. Use an edge for
each such leaf with t its depth. The bound at that edge is
imposed on *every* leaf, and after the comparison one follows
the actual displayed leaf. The rest can only supply a fresh
print, again too expensive. Sinks can just be comparisons to S.
This is related to
[Forward certificates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/forward-certificates.md)
but uses a different evaluation at every vertex.

**Check.** On temporary input from formal/ with Lean 4.33.1,
lake env lean --stdin checked Controller.Display.across and
Controller.Display.exclude, with input SHA-256
af4f5bfbbb159c50aafaaf4ab7ccaae764f01663e0310f859ecb892ad5346b4e.
The former uses actual parallel beta and Red. The latter uses
lexicographic induction, with arbitrary parameters and targets
and a choice of successor after the comparison. The local
display rules, switching property and leaf extraction are
hypotheses. The first run failed on constructor argument order
and existential binder syntax. After fixing those errors the
run passed. The reported dependencies of exclude were propext,
Classical.choice and Quot.sound. This is a test of the transfer,
not formal verification of the display lemmas.

## What is left

There are two important differences between this and obtaining
a closed finite example. If we link **any** two vertices agreeing
somewhere, evaluation is injective on the whole open fixed set.
But the argument at (2) loses the terminal bound. Even the
one-edge path from Pᵢ to itself then installs an actual raw
display to Pᵢ. That path is redundant as an equality, but
deleting syntactically reflexive trials still permits a path
from Pᵢ to I Pᵢ. No conclusion that the broad rule has a finite
or an infinite count follows.

Second, an extra class of prints neutral at the variable but
active at the comparison values would change the minimum. A
short display that leads to the first such print can no longer
be ruled out by the graph proof. The same issue arises for
negative trials without a positive chain. The next question is
whether this distinction between *where* the charge is applied
and *which evaluation* a chain can choose permits a payment
even for those first activations. Merely switching between
arbitrarily many incompatible normal arguments gives the
infinite count just proved.
