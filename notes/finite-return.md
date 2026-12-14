# A finite test for the two return laws

13 December 2026 · [issue 110](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/110) · base `47dfa62255c3e4767c585f22f2416e437ad1fac4`

> [Review and details of the literal comparison](../reviews/A080.md). The Lean results about specific lists assume the stated endpoint and link properties. The constructions and the signed graph analysis are ordinary arguments. Neither the two nor the three fixed data give a finite count on all closed inputs.

## Route before implementation

Work on [C016](../research/claims/C016.md) at n = 1 in the
[original calculus](../research/problem.md). Seek a single classifier
for the exact kernel with both maps on every closed term.

Start with the [literal data links](literal-return.md). Give each
additional input a pair of raw arguments by waiting for a data
presentation or an earlier equal input, as in [A026](../research/approaches/A026.md).
Guard the number of additional inputs by testing kernel reflection,
leaving the data links running. Show precisely what has to be proved
if a single test waits forever. Separate the inputs outside the data
from those convertible to data, including late conversions. Try to
replace the latter by actual literal presentations. Account for the
dependence of the classifier on its own input table.

Check the distinction between β and reduction, the collapsed index of
[A017](../research/approaches/A017.md), the path costs in
[A027](../research/approaches/A027.md), and failure of a finite count
outside the data. State which parts are ordinary arguments or checked
in Lean. Keep bounded failures UNKNOWN and distinguish this construction
from the full quantifiers of [Q001](../research/questions/Q001.md).

## 1. Result on 14 December

**C016 at n = 1 remains open.** Two delay conditions apply to
every classifier with the required kernel and return laws (§§2–3).
One proposed guard can stop permanently (§4). For one class of
recursive inputs we can compute the exact kernel (§§5–6). In particular
a single additional row can increase the number of fixed data from two
to three. It can do so even with a correct β-proof for its chosen answer.
Both counts leave infinitely many fixed classes outside the data.

There is also a positive control (§7). One classifier keeps the exact
kernel, returns both labels on the data, and gives both answers on a
computable sequence of additional inputs including zero terms. For
each of the two fixed data it exhibits the unbounded delay of §3.
A second version passes the delay test at every datum, including
targets chosen using the proof certificates (§8). Both examples miss
infinitely many other inputs. This is why the delay conditions by
themselves give no general impossibility result.

For systems specifying which inputs must agree, reverse, or return
a given pair, §9 gives an exact criterion for a computable assignment.
It is necessary for any realization of those requirements. It also
suffices on a class of recursive inputs. In one system every finite
subset of the inputs can get answers, but no effective assignment
works on all of them.

Use finite closed terms up to renaming, with = for β-conversion and →⁎
for finite β-reduction. Write “literal” for the specified syntax before
any reduction. There is no η-rule. Let

    eⱼ = λx.x(x(…x)) with j+1 occurrences of x,
    I = e₀,    δ = e₁,    Ω = δ δ,    ⟨a,d⟩ = λs.s a d,
    L = λx z.z x,    W = λu a d z.z (u u d a),    T(a,d) = W W a d.

For p = (u,v) put p⁎ = (v,u). Let E be coordinatewise equality extended
by making all diagonals one class and making (I,δ),(δ,I) another.
Fix closed C,U,V and put

    c(p) = C ⟨u,v⟩,    Z(p) = T(c(p),c(p⁎)),    D = {Z(p) | all p}.

D is a set of β-classes. By [slot recovery](../formal/FrontierResearch/Slots.lean),
equality of two T terms is exactly equality in each position.
Also L T(a,d) = T(d,a). The three requirements are

1. c(p) = c(q) iff p E q.
2. U Z(p) = c(p) for every p.
3. For every closed X there is q with U X = c(q) and V X = c(q⁎).

In Lean, T is `Slots.enc`, c is `SwapLabels.label C` and Z is
`Projection.out C`. These are the same terms by definition. The
first two requirements force any returned pair at Z(p) to be
E-related to p. With the third, V Z(p) = c(p⁎) follows since E respects
reversal. Let R X = T(U X,V X) and F X = L(R X) = T(V X,U X). Then
R retracts onto D. We have F³ = F pointwise and the only fixed classes
of F on **all** inputs are

    A = Z(I,I),       B = Z(I,δ).

Indeed a fixed input is in D by requirement 3 and equals its swap there.
Exactly the two specified blocks permit this. In §§4–7 both equations on
D will hold directly, even when requirements 1 or 3 fail. We check outside
D separately. Any fixed term of any of these F's has an abstraction reduct
by confluence. No assumption of normalization of a term or a slot is used.

## 2. How much can a comparison of two labels reveal?

Here C,U,V are unrestricted. Use the
[directed cost](../formal/FrontierResearch/Directed/Budget.lean)
`Compare i X Y`. There is a common reduct with at most i parallel
rounds from X and **any** finite number from Y. A round may contract
redexes already present, using the results of the inner contractions
when contracting an outer one. Idle rounds are allowed. The comparison
is enumerable, with no decision procedure presumed. Parallel diamond
gives a rectangle. Replacing X by any reduct costs nothing extra and
successive comparisons compose by adding their left costs.

**Necessary condition.** Assume 1–3. For any b,r ≥ 0 there are X,i,p
such that X is fixed by F and equals A or B, and

    Compare i (V X) c(p)       and       Compare i (U X) c(p⁎).

For **every** Y with `Compare (i+b) X Y`, we have Y ∈ D but there is
no q with `Compare r Y Z(q)`. Here Z(q) has the literal syntax above.
Hence the same comparison of X cannot reach any literal Z(q). It can
also be made to miss any given finite list of additional presentations
at once. Take r to cover all listed terms in D, which is possible by
confluence and finiteness. There is no need to decide which they are.

**Proof.** For s ≥ 0 use [the delayed fixed point](../formal/FrontierResearch/Directed/Delay.lean)
of λx.T(V x,U x) with h = s+4 extra binders. Call the term X.
It is an application of a suspended normal term to h copies of I,
its own suspended term and a normal code. After h forced contractions
it can restart and reduce to T(V X,U X). Before that restart every
nonidle round can only contract the next spine redex. Thus X is fixed
by F. If `Compare (k+s) X T(a,d)`, we claim there is j < k with

    Compare j (V X) a       and       Compare j (U X) d.

First advance the right term to an abstraction in three rounds and
use the rectangle. This costs at most three extra rounds from X.
The new common reduct has a binder. Strip the h forced rounds from
the left, leaving at most k−1 rounds from the restart term. Replace
that term by its reduct T(V X,U X) at no extra cost. The right path
is still a reduction from T(a,d). Each round on a T shape gives at
most one round on each of its two recorded arguments. The two shape
descriptions of the final term give literally the same arguments,
including under pending binders. This proves the claim.

Take s = b+r and minimize m with `Compare m X Z(p)` for some p.
It exists by X ∈ D. If m ≤ s, the claim with k = 0 is impossible.
Apply it with k = m−s to get the displayed matches at i < m−s.
Composing through any Y as in the statement would reach a literal
Z(q) in i+b+r < m rounds, a contradiction. The minimum is used
mathematically. No search for a least left cost is assumed.

**Lean.** [Budget.slots](../formal/FrontierResearch/FiniteReturn/Budget.lean),
[General.pay and General.two](../formal/FrontierResearch/FiniteReturn/General.lean),
[Gap.simultaneous and Gap.finite](../formal/FrontierResearch/FiniteReturn/Gap.lean).
The version `General.two` compares directly to T(c(p),c(p))
at an anchor representative p, without minimizing over all pairs.
The labels c(p),c(p⁎) then convert, but this does not by itself
transfer a cost bound. For the two different literal targets in
the statement one uses `Gap.simultaneous`. The order V,U above is
intentional.

## 3. A delay at any chosen datum, even with proofs of both answers

Assume 1–3. Fix **any** p beforehand. Use a procedure on closed syntax
X which always returns a finite nonempty list of joint witnesses q
and finite conversion proofs for requirement 3 at X. This can be
ordinary proof search. Allow a finite nonempty family of pairs U,V
for the same C satisfying the laws, with witnesses for each.
Allow an arbitrary computable bound n from X and the complete output,
terminating on every such run. There is an X = Z(p) for which

* X reaches no abstraction within n+3 parallel rounds. There is no
  `Compare n X T(a,d)` for **any** a,d, even with the right path unbounded.
* For every supplied q = (u,v), we have q E p. Neither u nor v reaches
  an abstraction within n rounds. There is no common reduct of u and
  v reached in at most n rounds **on each side**.

When p = (I,δ), all the returned coordinates normalize to I or δ
in the two possible orders at B. When p = (I,I), the returned
coordinates convert to each other at A. An arbitrary p need not
give a fixed datum. The positive events at the anchors can be
forced arbitrarily late relative to the complete certificates. The procedure may include every valid proof of
code at most a bound computed after the first success. A bound
depending on a least joint witness cost can also be defeated by
maximizing the desired computable function up to the cost of the
proofs actually found, provided the function terminates throughout
that finite interval.

**Proof.** Use [precompleteness on codes and the program recursion theorem](../sources/README.md#simultaneous-labels-and-retraction)
as in [the earlier waiting argument](general-return.md#choosing-the-two-hidden-arguments).
There is a total computable h(e) giving closed syntax convertible
to the closed result of program e on e whenever that result exists.
Compile a program from e ignoring its argument and using X = h(e)
in the following instructions. Kleene's theorem for this total
compiler gives an e computing the indicated partial function.
It suffices to have equality of partial functions. The program
first runs the procedure and computes n. The following tests are
finite because each term has finitely many parallel reducts per round.

1. If X reaches an abstraction within n+3 rounds, return Ω.
2. Otherwise, if any supplied u or v reaches an abstraction within n
   rounds or any supplied pair has a join within n rounds on each
   side, return Z(Ω, Ω Ω).
3. Otherwise return Z(p).

The procedure and the bound terminate at this X. The first branch
contradicts confluence because Ω has only itself as reduct. The
second branch forces every supplied q into the E-class of (Ω, Ω Ω)
by 1 and 2 of §1, applied to the actual first answer. This class
is a singleton on ordered β-classes. The literal terms Ω and Ω Ω each
reduce only to themselves. The witness coordinates are convertible to these distinct zero terms.
Confluence excludes an abstraction reduct of either coordinate and
excludes a join of the two. This
contradicts that branch. The last branch proves the assertion.
The three-round argument of §2 rules out the indicated directed
comparison. The proof would already work with certificates just for
the first return and its range, if available on every closed input.

[Late.diagonal and Late.last](../formal/FrontierResearch/FiniteReturn/Late.lean)
check the branch contradictions for one witness under the stated
implications and the special value at B. The effective construction,
finite family and choice of bounds are ordinary arguments. Compare
[the off-data result](general-return.md#6-a-necessary-condition-for-arbitrary-classifiers).
Here the hard input actually belongs to the prescribed datum. A
search for a data proof which is only required to halt on D is
outside the assertion.

## 4. Testing a guard that can stop at a finite list

This is an ordinary construction. Use the
[literal stage template and data links](literal-return.md#2-one-closed-classifier).
Write J(H) for the literal abstraction λa.item₀(H), using a fresh a
and the same list program throughout. Define three tags

    D₀(p) = ⟨⟨u,v⟩,e₀⟩,    A₁(X) = ⟨X,e₁⟩,    A₂(X) = ⟨X,e₂⟩.

The closed maps C,U,V are obtained by abstracting the inner pair,
X and X, respectively, in J of these tags. In the rest of the note
the literal representatives are

    c(p) = J(D₀(p)),       U X = J(A₁(X)),       V X = J(A₂(X)),
    Z(p) = T(c(p),c(p⁎)),  N(X) = T(J(A₂(X)),J(A₁(X))).

Thus N is the contracted form used for F. The representatives in
§2 use the applications before these contractions. This distinction
matters for costs. In [LiteralReturn.Program](../formal/FrontierResearch/LiteralReturn/Program.lean),
`op c 0`, `op c 1`, `op c 2` give C,U,V for list parameters c.
The tag Aᵢ(X) is `box X (witness i)` and the literal Z is
`dataAt c u v`. The equalities about applications follow by
`applyOp`, `labels` and `outs`. The expression N(X) is exactly
[`LiteralReturn.next c X`](../formal/FrontierResearch/LiteralReturn/Escapes.lean).
Keep four families of links

    D₀(u,u)   — D₀(I,I)          D₀(I,δ)  — D₀(δ,I)
    A₁(Z(p))  — D₀(p)            A₂(Z(p)) — D₀(p⁎).

A link H — K gives J(H) = J(K) by the stage expansions. These four
families already give all the required positive E-equations and both
data equations by congruence. A new row X ↦ q means **both** links

    A₁(X) — D₀(q),       A₂(X) — D₀(q⁎).

### The proposed guard

Enumerate all finite closed terms Mᵢ, with an optional special first
input, and any repetitions needed. For each i prepare a pair pᵢ by
totalizing the following partial calculations on codes. Search fairly
for a proof Mᵢ = Z(q) or a proof Mᵢ = Mⱼ with j < i. On the former take
q, on the latter take pⱼ. Use a fixed effective priority. One can
totalize the two projection calculations separately with the same
search and tie rule. Computing the syntax does not require running
the searches. At a hit we get Mᵢ = Z(pᵢ) by induction on i. Outside
D all equal inputs receive coordinatewise equal pairs. In fact
every index except the least in that class eventually points to a
smaller one in the same class. No conclusion of E-equivalence between
**different** hits at the same input is available yet.

Activate an initial row, then test each triple (p,q,t) in an effective
enumeration. Test for a proof c(p) = c(q) with code at most t. If found,
wait for p E q. Only after the test passes activate the next row and
start the next test. Running the data links never depends on a test.
An extra first test with an explicitly constructed certificate can be
included. If there is no permanent stop, every row is activated and
kernel reflection follows by applying the test at each actual proof.
We would have 1–3. A permanent stop gives a genuine kernel violation
with only finitely many extra rows. This uses the test schedule
of [A019](../research/approaches/A019.md), with the data links
remaining independent of the tests.

### Compiling the list

For precision, the numbered programs at the two ends of level k are
E₀ tₖ and E₀ (d tₖ), where t₀ is Church zero, tₖ₊₁ = s tₖ, s adds
two and d adds one. A position has address (k,side), hence a distinct
normal Church numeral. Take H = λr y.y (r r y), Θ = H H and use

    E₀ = Θ (λe t. (select t) B₀ … Bₘ t).

There are finitely many endpoint templates Bⱼ = λz.tagⱼ(e,t)
ignoring z. Use e literally in place of the enumerator in every
J of a template, with binders fresh. The selector on a numeral
computes a projection. Keep the four old families on a reserved
subsequence, with all raw terms decoded as in
[the original dispatch](literal-return.md#why-the-list-has-the-required-literal-reductions).
For additional effective rows, addresses can encode a row number i,
a stage s and a choice of the first or second link. Test by bounded
simulation whether the row was first activated at stage s, counting
individual machine steps, and use D₀(I,I) on both sides on failure.
Choose the side by parity. Finite reserved links can instead be
hardwired. In particular a permanent stop leaves only finitely many
actual extra payload expressions, even if some are unevaluated
decoders. Without a first-activation test this finiteness need not hold.

Ordinary input codes, raw coordinates and marker terms can be decoded
inside a template and need only give the specified classes there.
In particular the literal argument of an arbitrary row may be
a decoder convertible to Mᵢ. In §§5 and 7–9 write the **structure
of the loop** literally, with only its parameters decoded. To use a
self-reference to the final syntax in the guard, take a program
index e′ supplying the codes, separate from the bound variable e.
For each proposed e′ produce the finite syntax above with the
corresponding simulation programs. The total compiler for e′ writes
the searches, term-code generators and guarded enumeration referring
to that syntax. Use Kleene's theorem on this compiler, with the
operations distinguished by an input tag. Thus the computed codes
describe this very term. The self-application Θ gives the literal
copies of E₀ inside the tags. We do not infer anything about the
kernel merely from a fixed program index. See the
[collapsed index of A017](../research/approaches/A017.md).

The selector reduces on fresh variables to the selected variable by
weak head steps, since a non-head suffix cannot produce a variable
from a different root. Substitute the templates. Factoring an arbitrary
reduction of the list program up to its very endpoint gives either
an application with the original number last up to β, or a **reduction
from the chosen literal tag**. These are the two uses of
[Dispatch.consume and Dispatch.select](../formal/FrontierResearch/LiteralReturn/Dispatch.lean).
Those two lemmas do not fix the number of templates. The old structure
`Dispatch.Builds` with sixteen choices is not needed here.

### Which rows can break reflection?

Suppose every activated row whose argument is convertible to Z(q)
has pᵢ E q for **every** such q. Then the kernel is exact. To see this,
use the [literal comparison](literal-return.md#3-the-kernel-and-the-test-for-all-return-maps)
on equal endpoints with one indicator for each E-class. Give both
ends of each link the indicator of its associated pair, reversing
the pair for the second tag as displayed above. Unfinished number
stops can only meet at the same address. Two exposed tags must be of
the same kind. D₀ gives coordinate equality. Two old data arguments
in A₁ or A₂ give a smaller common reduct of the corresponding labels
by tag and slot projection. This is the strict induction step. A new
argument meeting an old one is covered by the supposition. Two equal
new arguments either share an answer outside D or both meet the
same datum and hence have E-related answers. Reversal preserves E.
This proves reflection by the same induction on common endpoint size.
Conversely a row with Mᵢ = Z(q) forces c(pᵢ) = c(q) by the row and
the first data equation. Thus a permanent stop requires an activated
hit with two answers **outside a common E-class**. Checking just
Mᵢ = Z(pᵢ) would miss exactly this possibility.

This reduction isolates a finite difficulty. It does not say the
guard must stop. When it does stop, §6 gives infinitely many fixed
classes outside D.

## 5. A certificate supplied by its own row

Put

    K = λd z.N(d d z),      Xᵢ = K K eᵢ.

Here K is [`Head.loop`](../formal/FrontierResearch/Head.lean) on
`LiteralReturn.payload c` and Xᵢ is `LiteralReturn.escape c i`.
The substitution calculation uses `Head.compose` and
`LiteralReturn.plugPayload`. Each Xᵢ reduces in two steps to
N(Xᵢ), so F fixes it independently of the assignments.
A row Xᵢ ↦ p immediately gives

    Xᵢ = N(Xᵢ) = Z(p⁎),      c(p) = U Xᵢ = U Z(p⁎) = c(p⁎).

Consequently Xᵢ = Z(p) too. The two row links and the old data link
for p⁎ suffice. This is an actual β-proof. In particular taking
p = (I,e₂) gives a hit at the requested p and violates reflection.
The proof of the hit uses the addition being tested.

### A first-proof rule with this failure

Here is an explicit variant to avoid assuming that an unverified answer
can be used as a proof of itself. Reserve the first input X₀ and its
two row links unconditionally, with a pair p₀ = (s,t) of **waiting
syntax**. Also reserve the ordinary first data link for p₀⁎. The terms
s,t can be written literally in these templates. Given their codes,
the calculation above constructs a finite proof of X₀ = Z(s,t)
without any reduction of s or t. Each link has its ordinary finite
stage proof at its reserved address. The selector at those addresses
uses the reserved cases without running the later enumeration.

Obtain s and t by the two diagonal totalizations of §3, with two
specialized program indices from one recursion theorem. More
explicitly, for a proposed index a let a₀,a₁ be indices ignoring
their inputs and running a on 0 and 1. Use s = h(a₀), t = h(a₁)
in the syntax constructed from a. Other input numbers can encode
the later guard tasks. The program written from a at input 0 or 1
performs the same search, putting the finite proof just constructed
first and checking it. Use the ordinary search afterwards if the
check fails. If the selected pair is **literally** (s,t), return
I at input 0 and e₂ at input 1. On any different pair return its
respective coordinate. This is a total compiler of programs. At
its fixed index it implements the first-proof specification modulo β.
In the special case the returned syntax gives s = I and t = e₂,
and hence the pair of waiting terms agrees with the selected pair.
In the other case the totalizer gives agreement directly.

The reserved proof does check, so the special case occurs. Give its
proof of c(p₀) = c(p₀⁎) first place in the guard after that row. This
test waits forever, since I and e₂ are distinct normal forms and e₂
differs from δ. The term therefore has just this one extra row. This
example is for an explicitly chosen tie order and implementation of
waiting. It does not establish failure for every proof order or every
totalizer. The ordinary fixed-row example does not require any
program recursion theorem at all.

### Exact kernel for an arbitrary list of these loops

Now allow any computably enumerable rows Xᵢ ↦ p, requiring all pairs
at a given marker i to be E-related. Keep the four families of §4
and use no other rows. Let H be the least equivalence containing E
and p H p⁎ for every row. Then

    c(p) = c(q)  iff  p H q.

Thus the kernel stays exact iff every row uses an already symmetric
pair. On D the fixed classes are precisely the original two and one
for each distinct previously proper reversal orbit represented by
a row. Indeed H is invariant under reversal, and the new equations
each identify just the two members of one such orbit. T recovers both
labels. Both data equations hold and F acts by reversal on D.

Here are details of reflection. At an occurrence of Xᵢ in a template
one may use K K t with t = eᵢ up to β. Take the assignment relation at
marker i to include both orders of every listed pair. The two orders
are H-related. More generally allow an input Y initially of form f t
with t = eᵢ and with the following property of **every** reduct P.

* Either P is an application with last argument convertible to eᵢ,
  or N(Y) →⁎ P.

For K K t this follows by factoring at its two head steps. For Y
with an assignment p require the reversed assignment only when F
actually fixes Y. Call this the local condition. In the second
alternative Y = N(Y), so the local condition applies.

Assign D₀(p) the pair p. Assign a node Z(p) or Y the pair p. A₁
of a node keeps the pair, A₂ reverses it. For every link require
E-related assignments at its ends, and the list stop property of
§4. Use the following induction on the size of a common reduct P
of J of two inputs. The inputs here are D₀ or either A tag on a
Y satisfying the displayed condition. We prove their assignments
are H-related.

1. [Links.extract](../formal/FrontierResearch/Links.lean) gives a finite
   chain on the inputs and actual list programs, consisting of links
   and joins at strictly smaller endpoints, in either direction.
   Equal source syntax gives related assignments. Programs have
   unique last numbers and are applications. The tags are abstractions,
   with their components recoverable. For Y the initial last argument
   determines i. Links preserve H.
2. At a smaller join, two unfinished list programs have the same
   address. A finished tag is an abstraction, so cannot meet an
   unfinished application. Finished tags must have the same kind.
   D₀ gives coordinate equality. Two A tags give a still smaller
   common reduct of the nodes. It suffices to compare the node
   assignments since H respects reversal.
3. A pending Y can meet another pending node only at the same
   marker. It cannot meet an exposed T with a literal J in the
   last slot. The [pending-slot exclusion](../formal/FrontierResearch/LiteralReturn/Escapes.lean)
   rules out even an application ending in eᵢ after reducing the
   last argument to normal form.
4. Both exposed nodes are now literal T terms with J's in both
   slots, reduced to the smaller endpoint. For Z(p) the first
   J input is D₀(p). For an exposed Y it is A₂(Y), which may be
   assigned p using the reversed assignment of Y by the local
   condition. Recover a strictly smaller common reduct of the first
   J's using [encSmaller](../formal/FrontierResearch/TwoClasses/Return.lean).
   Apply induction. No joining of consecutive conversions with
   an assumed size bound is used.

This proves reflection. The reverse implication follows from the four
data families and the row calculation above. The same induction works
for any reversal-stable equivalence containing E and relating all
assignments at a given marker, under the local condition. There is no
claim that an arbitrary input convertible to a Y has these stops.

[Table](../formal/FrontierResearch/FiniteReturn/Table.lean),
[Read](../formal/FrontierResearch/FiniteReturn/Read.lean) and
[Descent](../formal/FrontierResearch/FiniteReturn/Descent.lean)
check this induction. [Kernel.kernel and Kernel.exactIff](../formal/FrontierResearch/FiniteReturn/Kernel.lean)
check the equivalence and its criterion under `ListData c (Both r)`,
`Has c r` and `Compatible r`. Here `Both` supplies the two orders
in the comparison, even if a listed pair is not E-symmetric.
The conclusion is then `Joined r`, which can be larger than E. [Controls.count and Controls.three](../formal/FrontierResearch/FiniteReturn/Controls.lean)
check that a single row at 0 using (I,I) or (I,δ) gives exactly two
fixed data, while (I,e₂) gives exactly three. In the last case the
kernel is precisely `PairRel 2`. For a row displaying a β-variant
one may include it along with its literal representative in the
assignment relation. The same calculation gives the same H.
The syntax compilers, including the first-proof example, are
ordinary arguments.

## 6. Counting outside D, even when every short loop gets an answer

Allow **all** K K t from §5 with any closed t. Allow also finitely
many arbitrary additional payload expressions d₁,…,dₘ. No assumption
on their solvability, the assignments, or kernel reflection is needed.
Let S consist of these expressions, all the displayed K K t and all
literal Z(p). Assume only that whenever a list endpoint reduces to
⟨u,v⟩ with v = e₂, some Y in S **reduces** to u. This follows for
the compiled tables above by the stop property and projection of
a Church pair. At a finite stop include the actual decoder expressions
in the finite list.

Then F has countably infinitely many fixed classes outside D. On
infinitely many such classes V does not return **any** label c(p).
Changing U alone with this C,V cannot repair the law. This covers
even the case of assigning the diagonal to every simple loop, where
each of them is in fact a datum by §5.

**Proof.** It suffices that there be a uniform b such that every
fixed Y in S is within left cost b of a literal Z(p) or N(Y′) for
some Y′ in S. The data cost zero, K K t costs two, and on the finite
list take a maximum over its fixed members using Y = N(Y). Ignore
nonfixed members. There is no effectiveness claim about the maximum.

Delay the fixed point of λx.N(x) by h = b+4 binders as in §2.
Write X for that point. Suppose `Compare i X Y` with Y in S.
Then Y is fixed. Compose with its comparison, using at most i+b
rounds. By the proof of §2 the first slot now gives at some j < i

    Compare j J(A₂(X)) c(p)     or     Compare j J(A₂(X)) J(A₂(Y′)).

[Directed.Project.project](../formal/FrontierResearch/Directed/Project.lean)
gives, at that same left cost, a comparison of A₂(X) to the
right input of J or to an actual list endpoint. A Church pair keeps
both arguments under reduction and at most j rounds are needed on
each left argument. The tag number excludes D₀. For A₂(Y′) recover
a comparison to Y′. For the list endpoint the assumed reduction from
some member of S gives the same conclusion with that member.
This yields another comparison from X to S at j < i, impossible
by descent. Hence X misses S even up to β. The same projection
applied directly to V X = c(p) would also give a comparison to S.

Adjoin X to S and repeat. The hypothesis on list ends persists and
the uniform bound can be enlarged by the single cost from X to N(X).
Successive fixed points are pairwise inequivalent and outside D.
There are only countably many finite terms. See
[Budget.projectTag](../formal/FrontierResearch/FiniteReturn/Budget.lean),
[Delay.smaller](../formal/FrontierResearch/FiniteReturn/Delay.lean) and
[Outside.escape, Outside.start and Outside.noRepair](../formal/FrontierResearch/FiniteReturn/Outside.lean).

A second test applies to the tables in §5 even without a uniform
cost bound. At a blank marker i, assign Xᵢ either (I,I) or (I,δ)
in the **comparison proof only**. No list link changes. H always
preserves the property of being diagonal since reversal does.
If U Xᵢ equalled a label, its raw pair would have to be both
diagonal and nondiagonal. Thus Xᵢ is outside D when the data equation
holds. At two distinct blank markers give opposite assignments and
apply the same argument. The two terms differ. This proves an
infinite family as soon as infinitely many markers are blank.
[Spare](../formal/FrontierResearch/FiniteReturn/Spare.lean) checks the
argument, using odd markers for the infinite sequence.

## 7. A partial return with arbitrarily late hits at both fixed data

Use a uniformly computable sequence of closed terms Gₙ, each
convertible to I or a zero. Let bₙ be a computable bit, and put

    K(G) = λd.G (λz.N(d d z)),       Yₙ = K(Gₙ) K(Gₙ) e₂ₙ,
    pₙ = (Gₙ I, Gₙ (λz.e_{bₙ}) δ).

In Yₙ the marker is e with index 2n. Keep the four data families.
Add Yₙ ↦ pₙ for **every** n. The list never waits for Gₙ to run.
Use the two literal copies of K(G) in the template as in §4,
where G is a code decoder convertible to Gₙ. The final argument
can likewise compute e with index 2n. Both A tags have an
E-assignment determined by n, reversing pₙ for the second tag.

If G = I, then G x reaches the fresh variable x by weak head steps,
by the argument for selectors. Substitute the indicated abstraction.
Hence Yₙ reduces to N(Yₙ) and F fixes it. The pair pₙ equals (I,e_{bₙ}),
so the data equations and the row make Yₙ equal A or B as prescribed.
Every reduct before the last argument is consumed still has that
marker up to β. Any remaining reduct descends from N(Yₙ) by
`Dispatch.consume`. If G is zero, the operator K(G) K(G) is zero
by its first contraction and confluence. Its last argument can
never be consumed. Yₙ is zero, outside D and not fixed. Both members
of pₙ are zeros and they differ. Their final arguments are the
distinct normal forms I and δ, which survive because the operators
are zeros.

Thus every Y satisfies the two stop alternatives in §5. Assign every
pair E-related to pₙ at marker 2n. The reversed assignment is only
needed when Y is fixed, in which case it is already included. The
induction of §5 works with E itself. The kernel is exact, and both
labels are returned at each Yₙ including in the zero case. Every
odd marker is blank. The last argument of §6 gives countably
infinitely many fixed classes outside D, each with no first answer.
On D the count is two.

**Delay control.** Take n = 2m+j for j = 0,1, bₙ = j. Use Gₙ = I
up to conversion if program m on m halts, zero otherwise. To obtain
such syntax uniformly, use the totalizer and recursion theorem as
in §3. For each n race the halting computation against a search for
an abstraction reduct of the resulting term itself. Return I for a
halting win and Ω for an abstraction win. The latter is impossible.
If neither wins then there is no abstraction reduct. A single
program on n suffices by specializing its index for the totalizer.

Fix j. Take **any** procedure giving a nonempty finite list of valid
answers and a bound as in §3 which terminates on this family Y₂ₘ₊ⱼ.
If in every halting case at least one bounded event of §3 occurred,
those finite tests would decide diagonal halting. In nonhalting
cases the input is zero and every witness belongs to the singleton
E-class of the two distinct zeros by exactness and the row, so no
event occurs. A decider is impossible by running a program that
diverges on precisely the indices classified as halting, at its own
index. Thus even on this family some halting case avoids **all**
the bounded events. This holds for each j. A fast directed comparison
to any literal T is excluded by the three-round argument. There are
actual proof procedures on this family, including ordinary search
for the two answers. This control verifies the delay phenomenon at
both anchors without ever giving a total return on closed inputs.

[Wait.call, Wait.zero and Wait.fixed](../formal/FrontierResearch/FiniteReturn/Wait.lean)
check the stops and the two cases. [Selective](../formal/FrontierResearch/FiniteReturn/Selective.lean)
checks the assignments, the kernel implication, the answers' effects
and the unused markers. In particular `Selective.exactIffE` assumes
`ListData c r`, `Covers c` and `Compatible r` with no `Both`.
Its [`Realizes 1` conclusion](../formal/FrontierResearch/SwapLabels.lean#L28)
is the two-way label equality test. `Selective.allowed` supplies the
conditional reversal check on the call. The conclusions in
`Selective.outcome` assume the answers. The choice of programs,
realization of the list and answer premises, and undecidability
argument are ordinary mathematics.

## 8. One partial example passing §3 for every datum, even adaptive choices

This strengthening is an ordinary proof. It uses a different table.
The unswapped recursion below is specific to the auxiliary calls.
Keep the same formulas for the three closed operations. Change the
step **inside the even inputs** to the unswapped return

    P(Y) = T(J(A₁(Y)),J(A₂(Y))).

Use the following syntax for each natural number n. Write φₙ(n) for
program n on n, reading a terminating output as a pair of codes for
closed terms with default (I,I) on malformed outputs. Take Gₙ as in
§7 for this computation. Totalize the two projections of φₙ(n) to
give closed terms uₙ,vₙ, agreeing with the two outputs up to β on
termination. Computing these three pieces of syntax is total.

    D(G) = λd.G (λz.P(d d z)),
    Yₙ = D(Gₙ) D(Gₙ) e₂ₙ,
    qₙ = (Gₙ (λz.uₙ) I, Gₙ (λz.vₙ) δ).

Add Yₙ ↦ qₙ for every n and no further extra links. Both coordinates
of qₙ are zeros with different final arguments on divergence.
On termination they are precisely the output pair up to conversion.
The proof about the final marker in §7 applies unchanged to Yₙ. After
consumption, a reduct comes from **P(Yₙ)**. So on termination Yₙ
equals P(Yₙ) and the two links give Yₙ = Z(qₙ) regardless of whether
qₙ is symmetric. On divergence Yₙ is zero.

Here is the change to §5 needed to justify reflection. Use even
markers only for these unswapped calls. A pending call has its
unique marker as before. The mixed pending and exposed cases are
unchanged, since the last slot is still a J. At two exposed nodes
the first J input from a new call Y assigned q is now A₁(Y).
Its assignment is q **without any reversal**. Descend on the
smaller common reduct of the first J's just as for D₀(p). There
is no hypothesis about symmetry of q and no need to test halting.
The list assignments at marker 2n can therefore be just the
E-class of qₙ. All other steps of the induction refer only to
tag numbers, equality of markers, recovery of slots, E and its
reversal invariance. The kernel is exact. For the blank-marker
proof of §6 use ordinary swapped K K eᵢ at odd i. Its first J
input still uses A₂, and the two possible test assignments there
are already symmetric under E. Even and odd pending calls cannot
meet. Thus there are exactly two fixed data and still infinitely
many fixed classes outside D missing a first label.

In this **one** example suppose the proof procedure and bound of
§3 are required to terminate only on the displayed Yₙ. In addition,
allow the chosen target p to be computed from the input syntax,
the certificates and the bound, with termination on these runs.
There is a Yₙ = Z(p) avoiding all the bounded events of §3 for its
own run. This includes a separate such input for every fixed p.

Indeed the list is fixed before choosing the procedure. Given n
one can write the finite syntax of Yₙ without knowing φₙ(n).
Compile a program ignoring its argument that runs the procedure,
bound and target rule at Yₙ. If any of the finite events in §3
occurs (abstraction for the input, abstraction for either coordinate,
or a short two-sided join), let it diverge. Otherwise output p.
Choose n by the program recursion theorem. All preliminary
computations terminate by the promise on the Yₙ. On divergence
the input and two raw coordinates are zeros and the coordinates
are inequivalent, so the singleton E-class excludes every tested
event at **all** valid witnesses. That contradicts the divergence
branch. On termination we have exactly the desired datum, and
the failed bounded abstraction test excludes even a directed
comparison to T. This argument works equally with all finite
certificate lists for these maps allowed in §3. In §3 itself an
adaptive target is also allowed, by computing it before step 1.

The domain of this partial test is significant. It contains a
presentation of every datum and additional zero inputs. Its inputs
are either data or zeros, so it omits even the odd fixed terms
just constructed. No inference from this test to requirement 3
on **all** closed terms is valid.

## 9. A criterion for assigning answers on a whole system of recursive inputs

The next finite versus infinite test is an ordinary theorem. It also
identifies an obstruction that any full solution would have to avoid.
Work with a computably enumerable graph on the natural numbers. Allow
edges marked + or −, including self-edges, and requirements of the
form “at i give the pair p”, called pins. The pins also form a
computably enumerable set. A walk may use edges in either direction
and repeated edges. Its sign is the product of their signs, positive
for the empty walk. Transport a pair unchanged along + and reversed
along −.

An assignment gives each i a closed pair qᵢ. At a pin the assignment
must be E-related to the specified pair, and along each edge it must
agree with transport up to E. Call a component odd if it has a
negative closed walk. Every vertex in that component then has one,
by going to the walk and back. Let O be the set of those vertices.
It is computably enumerable.

**Criterion.** There is an assignment computable on codes iff the
following two conditions hold.

1. Transport between any two pins along any finite walk respects E.
   This includes a walk from a pin back to itself.
2. There is a partial computable bit function defined at least on O,
   constant on each odd component, agreeing with its pins. Here 0 is
   the diagonal and 1 the block of (I,δ).

Condition 1 alone is equivalent to a set-theoretic assignment. In a
pinned component propagate one pin along paths. Reversing one path
and then using another verifies agreement by condition 1. In an
unpinned component assign the diagonal everywhere. On an odd
component the only possible values are the two symmetric E-classes.
Thus from a computable assignment, searching for positive evidence
of membership in either of those classes gives the required function.

For sufficiency construct the syntax of qᵢ by induction on i. Totalize
the two projections of a common search, as in §4. Use the first of
the following finite successes, with fixed tie order.

* Find a path to a pin and transport its pair back.
* Find a negative closed walk at i, compute the bit there and return
  the indicated representative (I,I) or (I,δ).
* Find a path to j < i and transport the already constructed qⱼ back.

Use a fair search including the bit computation. In a component with
a pin every search succeeds and induction on i gives the prescribed
E-class. Any choices of paths agree by condition 1. In an odd component
without pins apply the same induction to the bit given by condition 2.
In a remaining component there is a least index k. Its search makes
no discovery. Whatever pair its two totalizations yield, every other
vertex agrees with its transport from k by induction on the earlier
pointers. Any two paths between the same vertices have the same sign
since a sign disagreement would give a negative closed walk. This
proves the criterion, including infinite components and permanently
unresolved computations.

### Why the criterion applies to all proposed maps

Let Xᵢ be any computable sequence of closed terms. Interpret an edge
as equality of the ordered pairs (U Xᵢ,V Xᵢ) and (U Xⱼ,V Xⱼ),
reversing the latter for a negative edge. Interpret a pin p at i as
the corresponding equalities to (c(p),c(p⁎)). Suppose the equations
hold, c is exact and both answers are available at every Xᵢ.
Search for a joint witness by β-proof enumeration at each i.
The exact kernel makes this a computable assignment. Thus both
conditions are necessary independently of any list implementation.

### Realization and a converse on the controlled inputs

Use the literal data links and the unswapped P of §8. Define

    D′ = λd z.P(d d z),        Xᵢ = D′ D′ e₂ᵢ.

Each Xᵢ reduces to P(Xᵢ) and satisfies R Xᵢ = Xᵢ. Use the marker
templates of §5. For + list the two links A₁(Xᵢ) — A₁(Xⱼ) and
A₂(Xᵢ) — A₂(Xⱼ). For − exchange the two tags at j. For a pin use
the two row links of §4. Use the same bounded enumeration and
filler links as in §4. The actual closed terms realize all the
displayed equations by the link expansions.

If condition 1 holds, choose any set-theoretic assignment. Give the
two tags on Xᵢ its two orders. Use a separate proof labelling for each
assignment on the same list. The links respect E, and the unswapped
step in §8 reads the same assignment at every exposed call.
Consequently the induction of §5 proves the kernel exact. No
computation of the chosen assignment is used in making the list.
The induction actually proves that any equality of J values on
the assigned tags respects **every** such assignment, since it
works for each assignment separately. For odd markers use the
unlisted swapped calls of §6 to get infinitely many off-data fixed
classes as before.

Here is the precise count on the designated inputs Xᵢ. A component
with a pin gives exactly the transported data by the link equations
and Xᵢ = P(Xᵢ). Such an input is fixed iff its pin is symmetric.
Without a pin no Xᵢ has even a first answer. Assign that component
first the diagonal and then (I,δ) in the comparison proof. An answer
would have to lie in both classes. Distinct unpinned components
likewise give different X classes by assigning them different
blocks. In an odd unpinned component the equations imply
U Xᵢ = V Xᵢ and all the Xᵢ there are one fixed class. In a nonodd
unpinned component none is fixed. Propagate (I,e₂) along paths
from one vertex to see that equality of the two labels would
contradict the comparison proof. Here we use Xᵢ = R Xᵢ and slot
recovery to test fixedness. The additional odd markers outside this
graph ensure countably infinitely many fixed classes in total, even
when all graph vertices are pinned.

Now ask whether one can build an exact instance giving both answers
at **every designated input** while keeping all graph equations.
This is possible iff 1 and 2 hold. Necessity was general. For the
converse add the computable assignment as one pin at every vertex
and compile the resulting list. The assignment witnesses 1 for the
enlarged graph, so the kernel proof still applies. This is a new
closed instance of the same templates. Adding links can change the
syntax and the classes of C,U,V and the Xᵢ.

### Every finite request can succeed while a uniform answer is impossible

Give each i a negative self-edge. If φᵢ(i) terminates with bit j,
pin i to (I,eⱼ). Impose no other pin. Condition 1 holds since both
possible pins are symmetric and a computation has at most one output.
A finite set of specified vertices can all be given answers in an
exact instance. Add their pins from a set-theoretic assignment.
This is a finite choice with no claim that it is effective in that
set. But O is all the natural numbers, and a total computable bit
function b as in condition 2 is impossible. Take an index d for
the program sending i to 1−b(i). At d the prescribed bit would
differ from b(d). This example separates compatibility of all finite
requirements from a single computable assignment.

In the original graph realization, the two maps agree on every Xᵢ.
At every index without a halting bit they fail to have a label
there, although they have both answers whenever a bit is returned.
This is a different obstruction from the single bad row of §5.
For general C016 the laws do **not** supply this last system of
signed equations. For example, the fact that L fixes T(a,a) does
not imply U T(a,a) = V T(a,a). Thus the obstruction does not
establish impossibility in general.

## 10. Verification and remaining question

**Lean PASS.** Proof commit `bcd2dab21b6f247241a8dc0e3c35c02947190125` on
`codex/tlca-25-finite-return`, based on the revision at the top
of this note. In a clean detached clone of that commit, run the
following from `formal/` with the pinned Lean 4.33.1, one worker.
The module named on the build line imports the other thirteen.

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.FiniteReturn.Controls
for unit in Budget Delay Outside General Gap Table Read Descent Kernel Spare Wait Late Selective Controls
do
  mod="FrontierResearch.FiniteReturn.$unit"
  lake env leanchecker "$mod"
  { printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/FiniteReturn/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

All 53 build jobs passed. All 14 module checks finished successfully.
Compared all 124 theorem names with the checked statements and axiom
reports, and compared each source file byte for byte with the clone.
No warning, error or placeholder was reported. There were 17 theorems
with no axioms, 4 with `propext`, 64 with `propext` and `Quot.sound`,
and 39 with those two and `Classical.choice`. These are local checks
of the scoped modules. The shared audit and imports are unchanged.

Read back in particular the hypotheses of `Gap.simultaneous`,
`Late.diagonal`, `Kernel.kernel`, `Controls.count`, `Controls.three`,
`Outside.escape`, `Selective.exactIffE` and `Selective.outcome`.
The laws are premises in the general implications. The list and
coverage hypotheses in the implementation results are substantive.
The effective constructions and their satisfaction of those premises
are ordinary proofs. The unswapped variant and the signed graph
argument in §§8–9 are entirely outside Lean.

**Finite check of §9.** With Python 3.12.5, no randomness, take three
vertices, all subsets of the six signed nonloop edges and three
negative self-edges, and at most one pin per vertex. Use two symmetric
values and one proper orbit. A direct search over all 64 assignments
agreed with signed reachability in 64,000 instances, 9,520 compatible
and 54,480 incompatible. Checked the possible values at every vertex
and separation between distinct unpinned components as well. This
tests the finite combinatorics only. Cases beyond the bounds and any
conclusion about general λ-terms from this test are UNKNOWN. To repeat
run the following block with `python3.12` and assertions enabled.

```python
from itertools import product
from collections import Counter
# 0,1 symmetric, 2,3 one proper orbit. None means no pin.
values = range(4)
reverse = (0,1,3,2)
vertices = range(3)
signs = [(x,y,neg) for x in vertices for y in vertices if x < y for neg in (0,1)] + [(x,x,1) for x in vertices]
vectors = list(product(values,repeat=3))
def image(x,b):
    return reverse[x] if b else x
def reach(edges,i):
    todo = [(i,0)]
    walked = set()
    while todo:
        x,s = todo.pop()
        if (x,s) in walked:
            continue
        walked.add((x,s))
        for a,b,t in edges:
            if a==x: todo.append((b,s^t))
            if b==x: todo.append((a,s^t))
    return walked
totals = Counter()
for mask in range(1<<len(signs)):
    edges = [edge for k,edge in enumerate(signs) if mask>>k&1]
    paths = [reach(edges,i) for i in vertices]
    solutions = [u for u in vectors if all(image(u[i],s)==u[j] for i,j,s in edges)]
    for pins in product([None,0,1,2,3],repeat=3):
        propagated = [{image(pins[j],s) for j,s in w if pins[j]!=None} for w in paths]
        valid = [u for u in solutions if all(pins[i]==None or u[i]==pins[i] for i in vertices)]
        assert bool(valid) == all(len(g)<=1 for g in propagated)
        totals['compatible' if valid else 'incompatible'] += 1
        if not valid: continue
        for i in vertices:
            possible = {u[i] for u in valid}
            expected = propagated[i] or ({0,1} if (i,1) in paths[i] else set(values))
            assert possible==expected
            if propagated[i]: continue
            for j in vertices:
                if i==j or propagated[j] or (j,0) in paths[i] or (j,1) in paths[i]: continue
                assert any(u[i]!=u[j] for u in valid)
print(totals, sum(totals.values()))
```

**Next question.** Can the finite guard choose each new pair so that
a permanent stop would give a system with a computable assignment
whose **actual row answers** respect every late meeting? Section 5
shows why one conversion proof per row does not suffice. Section 9
shows why compatible finite choices alone do not supply one effective
choice for infinitely many inputs. A construction must still handle
arbitrary closed terms outside the designated families. A negative
answer just for a list, a guard, or a system of extra equations would
leave the general retraction question open. Even exclusion of all
C016 classifiers would leave [Q001](../research/questions/Q001.md)
open without a separate argument.
