# Whole retracts between fixed points

24 December 2026. [Question on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8026474985).
Draft ff18b4d. Use finite lambda terms and beta throughout, with
no normalization restriction on any closed input.

## Question and test

In the [inverse test](inverse-feedback.md#3-what-is-impossible-with-an-abstract-fixed-point-equation)
one intermediate argument prevents all the proposed programs from
working. Can we impose the same obstruction on *entire retracts*,
including their full histories and all the programs reading them
back? Can we put them at any internal position on a shortest
path? This would give large sets preserved by F and missing a
proposed finite exhaustive list. A retraction onto such a set
would give a further fixed point by ordinary self-application.

Combine [the projection construction](common-retraction.md)
with [the path theorem](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/symmetric-pins.md#2-several-paths-at-once).
First test the need for correlated times on adjacent positions,
then whether a single finite calculation can transfer across an
unused row. Attempt an actual retraction onto the intermediate
set as opposed to a projection onto just one of its subsets.
Test the principal compatibility and transfer inferences in Lean.

## 1. Statement

Take closed F and a **finite subset S** of its fixed classes,
with at least two elements. It need not exhaust them. A tolerance
is a reflexive symmetric relation on closed classes preserved by
application in both arguments at once. It is then preserved by
every closed program of finitely many inputs in parallel.
Use ordinary path distance, infinite if there is no path.
Choose representatives for the distinct members of S.

There are distinct a,b in S working for every n ≥ 2. Fix n.
For each natural number r (the row), each internal position
1 ≤ l < n and each integer i there is a projection P(r,l,i).
The pair d = (r,l) is its label. Abbreviate P(r,l,i) by Pᵈᵢ.
Each is a closed abstraction, with the texts computable in
the indices after the finite choices for S,n. Write M for the
closed H fixing at least two members of S. Use all such H.

1. For **all** labels, all times and every H in M, at a free z,

       F(Pᵈᵢ z) = Pᵈᵢ₊₁ z,         Pᵈᵢ(H(Pᵉⱼ z)) = Pᵈᵢ z.                (1)

   Each image contains a copy of the whole closed quotient,
   via one common closed input code J. Even after an observation
   from M, the original code can be distinguished by applying
   **any** of these projections.
2. Values from different labels are disjoint, even after
   applying arbitrary, possibly different, members of M. Every
   observed value misses S. If some closed term has a
   nonrepeating forward orbit one may also keep the raw images
   at different times disjoint on each label.
3. At a given row r and time i take the path of sets from a
   through the n−1 full images in order to b. Use every edge
   between consecutive sets, with independent choices of inputs
   at the two ends. Let R be the least tolerance containing
   these edges for **all** r,i together. Then d_R(a,b) = n
   and all distinct members of S have distance at least n.
   In particular the entire image at l lies in

       L_l = {x | d_R(a,x) ≤ l and d_R(x,b) ≤ n−l}.                      (2)

   Internal levels are disjoint, c.e. on syntax, preserved
   by F, and miss **all** of S. The same holds for any program
   fixing a,b on the diagonal, with all arguments from the same
   level. Here preservation refers to each level.
4. There is a finite restriction on returning to these images.
   If a closed H sends a to an internal level, there is a finite
   set of rows E such that for any row r outside E,

       H(P(r,l,i) x) = P(s,k,j) y        implies   s ∈ E.                (3)

   All inputs and positions and both times are unrestricted.
   One can use b in place of a. The same conclusion holds for
   several arguments of H if the corresponding diagonal value
   is internal and all input rows are outside E.

In particular no retraction onto a whole internal level exists,
even though there are countably many disjoint sequences of
retracts filling part of it and F takes each such image onto
the next with an inverse there. No assumption about finiteness
of the **total** fixed count is used. It would be insufficient
even to have a retraction onto a portion of one internal level
containing a single representative of each of infinitely many
rows. We do not exclude an invariant retract entirely missing
the displayed images.

## 2. A path for a reply

Use [Symmetric pins §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/symmetric-pins.md#a-pair-that-works-for-every-length)
only for the following input data. There is a pair a,b as
stated. For the chosen n there is a path

    a = q₀, q₁, …, qₙ = b

whose generated tolerance R₀ puts distinct elements of S at
distance at least n. Use the actual finite terms as constants.
In particular for S = {a,b} the pair is prescribed.

For a proposed family define R as in §1. Proofs of edges use
finitely many path edges, applications, reflexivity, symmetry
and beta. Thus finite paths can be enumerated with their full
proofs. Include all the row numbers and times of the generating
edges used in a proof, even if an endpoint is beta equal to a
different expression. This does **not** require listing every
occurrence of a program in some reducible expression.

Suppose a stage j can force, for all labels d in any specified
finite list and all the needed times i ≥ −j,

    Pᵈᵢ x = F^(j+i) v_d              for every x,                        (4)

with v_d chosen as part of the reply. Several assignments can
be made together. Below we explain the precise sense in which
these replies are available. Here are the tests and why a
positive certificate followed by the stated reply is impossible.

* For a path shorter than n between different members of S,
  take v_(r,l) = q_l at every used row and position. Each
  generating edge of the proof becomes the image of a path
  edge of R₀ by a **single** F^(j+i), including at the
  endpoints because a,b are fixed. Thus the whole proof is
  valid in R₀. Notice the two positions of one generating edge
  must use the same time. Different edges need not.
* For an equality H(Pᵈᵢ x) = G(Pᵉₖ y) with d ≠ e, H,G in M,
  choose different elements of S fixed respectively by H and
  G and use those as v_d,v_e. For H(Pᵈᵢ x) equal to an s in
  S use a fixed value of H from S different from s. Positive
  proofs give the needed indices in the finite list, with no
  decision of inequality of arbitrary terms. For unobserved
  collisions on a single label at different times take the
  nonrepeating term as reply if using that option.
* For (3), take **one particular certificate** of the two
  paths in (2) for H(a) and let E be the finite set of rows
  in this certificate. Test the conjunction of the certificate
  and a violation with both r,s outside E. Give all used labels
  from E their q_l values. Give the input and output labels in
  the violation the value a. Their being the same label does
  no harm. This makes H(a) = a while the paths put H(a)
  strictly inside the path in R₀. In particular b would have
  distance < n from a. Likewise for b and for multiple
  arguments. The argument works even with arbitrary closed
  programs fixing the chosen endpoint applied to each input
  and to the output before comparison.

In the last test E refers to the **edge certificates** only.
H, the other programs and the arguments may use the very
projections being tested, at any label or time, in their texts.
All proof steps still hold with the actual replies. No step
specializes only a chosen occurrence inside a closed program.

These contradictions imply the conclusions once the tests are
implemented. In particular R contains length n paths by
definition. The bounds in (2) are exact by the triangle
inequality, proving disjointness. If an internal level contained
a member of S, one of the distances to a different endpoint
would violate the lower bound. Parallel application to paths
from a and to b gives the preservation assertion. For (3), the
one certificate works against **every** proposed violation.
An idempotent on a level would fix each of its image points,
contradicting (3) for an image meeting infinitely many rows.

## 3. Simultaneous implementation

Here are the changes to [the stream proof §§2–4](common-retraction.md#2-a-strict-reading-at-a-wait).
Use A = S in that proof and the same orientations for its strict
reading test. Take a single sequence of waits t_j as there with
ordinary replies

    t_j = λx.F(t_(j+1) x).                                             (5)

Write ⟨d,u⟩ literally as λf.f d u with d the numeral coding one
label. Let Z = Ω. In place of the old list of observer and
time pairs, use all triples (H,k,d) with H in M, k natural,
d a label. Arrange k ≤ the zero-based cell number. Include
the identity observer. Keep the initial self-instruction C₀
and provide in that cell the instruction

    λv.Z(H(t_k ⟨d,v⟩)).

Use the same gate on the stream. Cell h is supplied once the
first h waits have given ordinary replies. At the first
permanent wait j all cells through j inclusive are available,
and the next one remains a waiting computation. The program
selecting an unavailable instruction has no abstraction reduct
and is not beta equal to Z, by the unchanged selector argument.
Write C = C₀, D = C C in composition notation as there. Hence
D² = D, and D Q D = D for each supplied instruction Q.
With d₀ any one label, put

    Pᵈ₋ₖ = λz.t_k ⟨d,D(Z z)⟩       (k ≥ 0),
    Pᵈᵢ  = λz.Fⁱ(Pᵈ₀ z)              (i > 0),
    J u  = t₀ ⟨d₀,λw.u⟩              (fresh w).

All expressions in the tests of §2 are now finite syntax.
Schedule all proposed certificates in those tests, using one
trial per wait and assigning any with a negative time −k that
is a **designated** occurrence or an edge of the proof to an
index j ≥ k. For example in (3) cover both arguments of the
tested equality and every indexed edge in the two paths. Other
program texts in the same trial need no bound. As in the
stream proof use numerical self-reference on one interpreter
of the programs for the waits and the cells. This checks finite
certificates, without running any term that the proof mentions.

On a valid certificate prescribe as answer for t_j the program
reading the first coordinate of the input pair and returning
v_d by a finite table, arbitrary off the specified indices.
If this is the first nonordinary reply, the earlier ordinary
replies give precisely (4), even at a free input. Thus no
test in §2 can be the first exception.

### Retaining the labels at a first permanent wait

Also schedule the comparison tests of the stream proof for
**one** P(d₀,0), using the label and time notation. Test its
values at the members of S and all J u. Use the same reply
as there, running the impossible strict-reading search for
t_j on a valid comparison, and in the two-J case additionally
allowing the ordinary reply if a proof of u = v is found.
On a miss of any scheduled test give (5). The strict-reading
search cannot lead to a reply by the two-way argument of
[§2](common-retraction.md#2-a-strict-reading-at-a-wait).
Thus the remaining possible first exception is a permanent
wait at j on one of these comparisons.

At that wait replace the stream in the generator by its
available prefix and the pending tail as in the original
proof, before taking any common reduct. Each active instruction
now has form

    λv.Z(G(t_j ⟨d,v⟩))             with G = H following F^(j−k) in M.

Every head stop of a word is of the same kind as in
[§3](common-retraction.md#3-words-and-a-boundary), with the
third stop now Z(G(t_j ⟨d,w⟩)) for a remaining word w. Such
words have no abstraction reduct. A comparison of two outputs
of observers on t_j supplies a common reduct of their operands
**inside the original endpoint** by strict reading. For literal
pairs, factorization through the binder and bound head gives
a smaller common reduct of the two second coordinates. Thus the
two-third-stop case still descends to a smaller comparison of
words. This is stronger than just projecting a beta equality.

Members of S are safe labels by strict reading. So are the
J u since t₀ x = Fʲ(t_j x) at a supplied argument, and a
second coordinate λw.u cannot meet a word w′.
These labels miss S and equality of J labels implies equality
of the original u's by the same reading and the pair test.
Consequently a putative comparison at the chosen projection
first gives equality of the paired operands via Fʲ after t_j,
then equality of the input labels by the descent on words.
No permanent wait is possible, including in the two-J case.

All cells are therefore supplied. Equation (5) gives the time
law. In the other equality of (1), the occurrence between the
two copies of D is an instruction for (H,k,e) when j = −k,
or for H following Fʲ with time zero when j is positive.
Thus D Q D = D gives (1) at free z. Applying the previously
tested projection recovers the labels from every observed
value by (1). This proves the claims of §1.

## 4. All programs on a level together

In fact put two more kinds of trials in the same schedule.
They still have only the impossible positive replies of §2.

### Evaluation on independent assignments

Build expressions using arbitrary values Pᵈᵢ x as **designated
leaves** and ordinary closed programs as operations. Any closed
parameters may appear in the operations. On an assignment of
S-values to labels, evaluate the expression by replacing those
leaves with their assigned values. Include a test for a beta
equality of two original expressions and proofs that some one
finite assignment makes their evaluations *different members
of S*. On a hit use precisely that assignment for (4). Since F
fixes S, the original expressions agree with their respective
evaluations. Thus the hit is impossible. In particular:

* When restricting to programs mapping tuples from S back to S,
  the values generated from **whole images** have well-defined
  functions of the assignment in S. Equality of values implies
  equality of these functions. This describes a surjective
  homomorphism onto the algebra of finite expressions on
  variables indexed by the labels, evaluated as functions on
  S. Even if a program contains projection texts, its table on
  S in the final installation is used. Proofs of its relevant
  entries are included in each trial. There is no need to test
  what table a program *will* have before using it.
* A truth table on finitely many variables can be recovered
  computably on this domain of closed values. Search for any
  generation proof including the operation tables on S. Discard
  dummy variables. Two different such tables obtained from
  one value must agree on their combined variable list by the
  first assertion. In particular their sets of essential
  variables agree. One table is attained for every expression,
  by taking e.g. the time zero images at a fixed closed input.

For example, close the images from any one internal position
under all diagonal-preserving operations on S (the tables send
(s,…,s) to s for every s in S). The resulting c.e. subset of
that level is closed under F. It maps onto functions each using
at least one label. F preserves those functions since it fixes S.
Two such closures on disjoint label sets are disjoint.

### What can hit a row

For x on an internal level say that row r is reached if for some
i,j ≥ 0, some time k, position l and y,

    Fⁱ x = Fʲ(P(r,l,k) y).

Allow a further variant for direct observations. On the left one
can instead use H(x) for any closed H fixing a and b. On the
right one can apply a closed G fixing a and b as well. This
variant is c.e. and includes the first relation.

For either test **every** level certificate for x includes row r.
Indeed include the direct observation test with a certificate for
x omitting row r. Reply with the q-values on its used rows and
a on row r. The paths in R₀ still witness x at its internal
position, hence H(x) at the same position, whereas the other
side gives a. This is impossible. In particular any single
certificate for x gives an upper bound on the rows reached
under the first test by **its entire component**, since meeting
under F is transitive. This uses no injectivity of F.

Consequently any closed program with all values on internal
levels can reach only **finitely many** rows over its entire
range, even with those direct observations. More generally
allow a total algorithm on names of closed terms giving answers
on internal levels, respecting beta only up to meeting under F.
Then the same conclusion holds for the first test. The answer
level is allowed to vary.

Here is the proof for the general claim. At the name of a
waiting term w compute its answer and a level certificate with
row set E. Search for **any** input whose answer reaches some
row outside E. On success let w return that input. Use numerical
self-reference so the answer is computed on the original text
of w, even when it eventually returns. The new answer then
meets the original answer under F, contradicting the certificate
bound. Hence the global set of reached rows lies in E. This
gives an effective bound from an algorithm satisfying the
promises. With actual beta-respect the same proof uses the
direct observation test. For a closed program applied to a tuple,
use one input carrying that tuple.

Even varying over all inputs thus fails to cover the displayed
images up to meeting. In particular the natural numbering of
**any whole internal level**, either by beta or by components,
is not precomplete. To see it directly, take names with level
certificates. Send one to a point at that position on a row
outside its finite bound. This is computable and avoids even
its component. A precomplete numbering admits no such map on
names. Indeed totalize the partial diagonal d(e) = φ_e(e)
modulo the numbering, then take an index of the totalizer
followed by the proposed avoiding map. At that index its
output must be equivalent to its own avoided input.

## 5. Units cannot occur along any such shortest path

For any internal x, put m = max(l,n−l) < n. The mth power
of R is a tolerance, by padding paths and using compatibility
in parallel. Thus a and b are each related to x by it, yet
not to each other. In particular no closed E can satisfy

    E(a,x) = a,                   E(x,b) = b.

More generally the two occurrences of x in this test may be
independently chosen from *any* of the internal levels, just
using m = n−1. Even a finite collection of coordinates with
those directed changes can be tested at once.

If a,b belong to a monoid with a closed multiplication, no
internal x is an invertible element of that monoid. Otherwise
use E(u,v) = (u · x⁻¹) · v. The prohibition holds simultaneously
for every such operation and every program preserving the two
endpoints applied to any one level. It holds regardless of how
many units there are. In particular one cannot extend the
inverse argument for a fixed class to every point with a
complete backward history when the proposed list of fixed
classes consists of units and has at least two elements.

## 6. Checks and limits

From formal/ at draft ff18b4d use Lean 4.33.1 with
`lake env lean --stdin` separately on these temporary files.

* PairR.lean, SHA-256
  `9398ae65d807608e6a69ec7d683b205c4373b4cba7bde225082a86a5588da068`.
  PASS. SharedR.pairStrict checks that strict reading descends
  from an observation on a literal pair to its second coordinate
  at a strictly smaller common reduct, for actual closed lambda
  syntax with no assumption that the coordinate normalizes.
  It uses the same strict-reading hypothesis as HistoryR in
  the common retraction proof. Axioms propext and Quot.sound.
* StepRows.lean, SHA-256
  `5b5945d894d639031b158b5e39a8e82cc39c936661517f585c8ecc8ed96a1f36`.
  PASS. StepRows.mapPath checks transport of the entire
  generated tolerance and paths, given a common iterate on each
  generating edge. StepRows.violation checks the resulting
  endpoint contradiction for a fresh row. Axioms at most
  propext and Quot.sound.
* FiniteRows.lean, SHA-256
  `a46c45a3d9c3be64c2c116d03ae7d608f0f9788e33c008c77f2726bafba15fe5`.
  PASS. FiniteRows.finite checks the global bound on a
  name-respecting family given the local bounds and the
  diagonal reply condition, with no axioms.

The construction of the waits, proof by first exception and
effective interpretation remain ordinary mathematics. These
checks do not formalize the path theorem or the strict reading
theorem. The finite bound prevents a return covering a whole
level, even at the level of algorithms on syntax. It permits
an invariant retract or a fixed term on a **single** row.
Can one obtain either there? The [original problem](../../research/problem.md)
remains open.
