# Can different histories reach different productive components?

24 December 2026. #149. Starting draft 0723036. Ordinary finite
terms and beta only. No restriction to solvable inputs.

## Question and first test

[The component construction](rigid-carrier.md) cuts out a
whole family inside an infinite fixed set by a demand test.
Suppose another operator has only finitely many solutions.
Can even one of its solutions, observed by a closed program,
land in the component without forcing the same component
on every sufficiently late image?

Use the two open collision equations in one context. On the
first axis test whether the moving input can be called at
unbounded depth. On the second axis the other argument is
an arbitrary earlier member of a history. Check carefully
that it can replace the fixed centre in a *computation*.
It cannot in general replace it in a beta equation.
Then try to transfer a whole literal recursive call to a
demanded site of every later reduct. A failed transfer in
an unobserved part of the driver need not contradict anything.
Check the logical step and the case of projections through
nested occurrences in temporary Lean. The intended route
to infinitude is to separate two histories at one observation.
One would still need to handle arbitrary pairs missed by
all such observations.
## 1. Result

Use the notation of [Rigid carrier](rigid-carrier.md). In
particular C(Q) is the productive component with the direct
driver of text Q. Its members have representatives

    λb₁.b₁(…λbₖ.bₖ(T_Q(w))…),                                             (1)

including arbitrary dependence of w on the exposed binders.
A **deep** point is in the image of Fⁱ for every i ≥ 0.
A **twice-deep** X admits for every i a deep input Y with
X = Fⁱ Y. Predecessors need not have been chosen coherently.
Every positive-period point is twice-deep.

**Theorem.** Suppose some closed observer H takes a twice-deep
X into C(Q). Then at least one of the following holds.

* There is a closed beta injection of *all* closed terms into
  the actual fixed classes of F.
* For some N the open term H(Fᴺ z) reduces to (1), with z
  allowed in w and nowhere else. In particular every sufficiently
  late image is taken by H into this *same* component.

Thus two such observations at the **same H** in different
components C(Q), C(Q′) force the injection. Indeed it suffices
for the second point to be deep and its observation to lie
outside C(Q). Both conclusions concern all fixed classes
of the original F. There is no assumption that H commutes
with it, nor that the two observed values are B-fixed.
In particular the test works for B-fixed inputs with identical
infinite unary trees even if the states inside the two drivers
generate every closed term.

There is a version for the component of productive open f
programs in [§6](rigid-carrier.md#6-the-same-count-on-genuine-fixed-point-combinators).
In this case use H(X) f with f fresh. The conclusion is the same
open factorization with f heads, including z only in the state.

The main assertion below is more general. It says what happens
if **no one finite power** already gives all the finite views
of an observation. See the [earlier pointwise budget](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/uniform-views.md),
[open queries](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/paired-inputs.md),
[repeated calls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/changing-arguments.md)
and [nested guards](nested-guards.md). Here the calls must be
**literally present before evaluation** at every later reduct
of one spelling, and a specified missing observation has to
use them. They need not be visible in the tree itself.

## 2. A comparison for one finite view

Write Ω = (λx.x x)(λx.x x). Use ordinary finite Lévy–Longo
views. A hole can stand for anything. One may expose a lambda
and enter its body, or expose a variable head with its exact
arity and enter any of its arguments. Exposure means existence
of a finite reduct, with bindings respected. This is equivalent
to finding the requested constructors by weak head evaluation
with descents. Such views persist under reduction. One path
suffices to witness a missing view, since finitely many
compatible paths can be assembled by confluence.

Use also the following two facts.

* A view at Ω in one argument persists on any replacement
  there. Ω has just itself as reduct and cannot supply a
  binder. The view even lifts to a fresh name.
* If L(a,Ω) and L(Ω,b) have a common view, L(x,y) has it
  for arbitrary x,y, even fresh variables. Indeed lift the
  computation in each Ω coordinate. In the program with both
  variables free a first need to use one of them as head
  before completing a requested path is impossible, by the
  corresponding one-variable exposure. This is also the
  [two-mask rule](../../formal/FrontierResearch/BohmView.lean).

Take the whole call U(t) from [Nested guards §1](nested-guards.md#1-statement),
writing Q₀ for *its* normal code of F, unrelated to Q.

    D₀ = λd q a v w b.q I,     P(t) = λx.x D₀ Q₀ t (x x),
    U(t) = P(t) P(t),          Q₀ I →* F.

Suppose two different closed tags (different modulo beta)
have the same value V of U. Otherwise λt.U(t) is
already the required injection, since all U(t) are fixed.
Choose reductions of the two calls to one join J. Track
each original call separately. The halves can only change
inside the tags. On contraction of a tracked P(a) P(b)
pass the mark to the new U(b) in

    P(b) D₀ Q₀ a U(b).

The left part before U(b) reduces to F. Start at generation
zero, increasing by one at such a contraction, copying or
forgetting marks at ordinary exterior steps. Take p positive
strictly larger than all generations used on either path.
At generation j reading the mark as F^(p−j) x preserves the
steps up to beta, from Fᵖ x. This includes steps under
binders and reductions in arbitrary tags.

Call the marks on J red from the first path and blue from
the second. Within a colour they are disjoint. They cannot
coincide between colours by inequivalence of the tags.
A proper overlap must be inside a tag since the rest of each
half is normal. Change only the **outermost** marks of the
union. Use F^(p−j) x at red, F^(p−j) y at blue. Call the
result M(x,y).

**Caution.** With arbitrary tags it is unsafe to claim the
two open beta equations for M by this argument. The beta
equations hold for disjoint marks. For the general case we
use the outermost-occurrence method of
[Erasing arguments §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md#4-forcing-a-display)
twice, with different bounds. In particular at closed w,

    H(M(w,V)) and H(Fᵖ w) have the same finite views.                   (2)

Indeed F^(p−j) V = V restores each outermost blue call up
to beta. Compare with making **all** red changes and no
blue changes. That reading gives Fᵖ w up to beta. Inside
a blue call it can alter tags. This does not change views.
A mixed call with any tags can be expanded arbitrarily many
times to F applied to another such call. Every finite view
in any context using such a call uses only finitely many
tracked contractions. Cut the marks just beyond that
number with F powers ending in Ω, as detailed next. Such
a view therefore holds for any other mixed call too, by
the first fact above and unfolding. Apply this one position
at a time. This proves (2) without asserting equality of
the changed tags or even of the blue calls.

**The two separate readings.** Fix a deep Y and put X = Fᵖ Y.
For the first reading make every blue change in J with input
Y, including those inside red tags, leaving all other material
as written. This gives a spelling of X. The outermost red
marks of the union still in this spelling are whole calls,
possibly with changed tags. Give them their original generation
numbers. No blue change was made except at a blue mark, so
replacing just these surviving red marks of generation j by
F^(p+m−j) Ω now gives literally M(Fᵐ Ω,Y). For the second
reading reverse colours, getting a spelling of X for which
the analogous cuts give M(Y,Fⁿ Ω).

For a view v of H(X), follow a finite witnessing reduction
on this second spelling under H. Any surviving marked call
is an application of an abstraction and hence cannot itself
supply any constructor of v. The entire intact call lies
in a hole. Make n large enough to pay for all generations
on the reduction. Replacing the calls with the remaining
powers to Ω preserves the displayed constructors and reads
the original expression up to beta with its cuts. Thus

    H(M(Y,Fⁿ Ω)) shows v           for some n depending on v.           (3)

The same proof justifies the finite cut used in (2), and
works for (3) without assuming the reading itself is a
forward reduct of X.

**Keeping one bound fixed.** Suppose for some m,

    H(M(Fᵐ Ω,Y)) shows v.                                               (4)

Then H(F^(p+m) Ω) shows v. Indeed write Y = Fᵐ a = Fⁿ b
using possibly unrelated preimages. Consider

    L(s,t) = H(M(Fᵐ s,Fⁿ t)).

Statements (3) and (4) give the tests at (a,Ω) and (Ω,b).
The two-mask rule gives the view at (Ω,V), so use (2)
and fixedness of V. In particular a single m working for
(4) for all v gives **one finite power** for the entire
observation, with no bound on the other n's. All this
uses actual closed preimages rather than any simultaneous
choice of infinite history.

## 3. Literal calls which cannot all be left unused

Call a position of R demanded for a displayed finite path v
if the weak head evaluation for v reaches that subterm at
the head of the current computation. Follow positions by
closures or equivalently mark them and their copies before
starting evaluation. In particular for a marked mixed call
this requires a contraction of the entire redex. Work later
in a discarded part of a larger term is insufficient.

Take any twice-deep X. For the collision above choose Y deep
with Fᵖ Y = X. From **any** spelling of H(X) one can reach a
reduct R₀ with the following property, for some constant c ≥ 1.

* After any r parallel beta steps from R₀, including r = 0,
  take a finite path v displayed in H(X) and missing at
  H(F^(p+m) Ω), with m ≥ c+r. Among the literal mixed calls
  in this new spelling is one demanded on that path. Its
  marked line of descent gives at least m−c−r+1 successive
  generations of activations on the path. Other events can
  intervene. The tag at the first one can already have
  changed as explained in §2.
* The same statement holds simultaneously for any finite
  list of chosen collisions, taking c large enough, with
  their respective p's. One can equivalently specify a
  **common total exponent** d = p+m, absorbing p into the
  constant. Under finite fixed count use, in particular, any
  prescribed finite set of different closed normal tags.
  Then the demanded calls for different tags are disjoint
  in the spelling before evaluation.

Here a parallel step contracts any selection of existing
redexes from inside out, possibly none. To see the first
assertion join the given spelling with the first reading
of §2 under H. Track its red marks to R₀ and onward.
Take c larger than every generation needed up to R₀. Each
further parallel step raises any surviving generation by at
most one, since a newly born successor redex cannot also
be contracted in that step.

Continue the tracking on the actual evaluation for v.
If there is no contraction of a mark of generation p+m,
every contraction on this path is paid for by cutting to
p+m. Indeed one cannot reach a higher generation without
first contracting one at p+m, and at the final display
all intact marks are under holes of v. Equivalently expose
the path by weak head reduction under the indicated
constructors. This is a finite reduction to a display.
The cut gives (4), contradicting that v is missing.
Follow one such activation back to its ancestor in the new
spelling. It has starting generation at most c+r, giving
even the slightly stronger count p+m−c−r+1. This proof
counts a chain of actual parent calls, not just contractions
at the same arity.

For a finite list use confluence to join all the readings
before fixing c. Evidence from each one travels forward,
independently, to the common R₀. Under the finite-count
hypothesis all U(t) agree by the finite-range argument
in [Nested guards §2](nested-guards.md#2-a-source-of-changes-in-each-late-image).
Choose distinct normal labels for the two sides at each
test. There is no overlap or change of label, initially
or at a subsequent contraction. A literal U(t) has normal
proper subterms. This gives the second assertion.

Thus if there is no one exponent supplying all the views,
**every later reduct** after R₀ contains such demanded
calls. One can use the same path for all the tags at an
arbitrarily large common d, since any failure of a finite
view includes failure along one of its paths.

## 4. Application to the rigid components

Suppose H(X) lies in C(Q), with X twice-deep. Suppose also
that the explicit map t ↦ U(t) is not injective. Choose one
collision. Apply §3 and reduce R₀ onward to a spelling (1)
using cofinality. This is a finite reduction of some length r.
No marked mixed call P(a) P(b) can occur outside w in (1).
The only redex outside w is the self-application of the
driver. Its left half has two leading binders where P(a)
has one. An occurrence in w cannot be demanded on a finite
path, since even replacing the whole w by a stuck symbol
permits every layer. Hence for m = c+r, H(F^(p+m) Ω)
has all the finite unary layers. Put N = p+m.

Take any closed a with Fᴺ a = X. The program z ↦ H(Fᴺ z)
is productive at Ω and hits C(Q) at a. The no-incoming-edge
argument of [Rigid carrier §4](rigid-carrier.md#4-a-whole-productive-component)
gives the claimed **open** spelling (1). In particular all
H(Fᴺ t) lie in C(Q), even when the new state diverges.
For a productive program at free f, do the same with
the observation λf.H(X) f, using the paths under that
binder. The R* form still has just the driver redex outside
the state, and f is rigid. The open factorization of H(Fᴺ z) f already suffices.
Even H(Fᴺ z) itself has a lambda reduct, since the free f
can come to the head only after the closed-in-f operator
supplies a binder. No eta rule is needed.

This gives a direct test at **one input**, without exhibiting
a second rigid code. Even an operator with a singleton fixed
set passing through this component must send every closed
input into it after a bounded number of steps. For example B
itself has no such bound at the identity observer, since Bⁿ Ω
always fails the next layer. It does have the injection, as
expected. At a constant operator returning a member of C(Q)
the bound is one.

## 5. Checks and limitations

Ordinary proofs above. Lean 4.33.1 from formal/ at 0723036,
building the existing FrontierResearch.UniformViews.Cone
dependency, then `lake env lean --stdin` on temporary inputs.

* ViewExchange.lean, SHA-256
  `3a32aba1b0ef2db089a906b4ed9391636873d9981a325d43a1fa5e7dbdba990a`.
  PASS for the exchange with the two beta equations.
* PairSplit.lean, SHA-256
  `e66459b4295f1b61ea2fcfde1f083273113466a575fadebd8f5f22d9bee303bb`.
  PASS for the needed strengthening to only the one-way view
  implication in (2), and for keeping m uniform over v while n
  may vary. These checks use the project definitions of views,
  deep points and powers, and the mask proof with two different
  fillings. No added axiom or placeholder. The active call
  tracking, changed-tag case giving (2), and the demand test for
  the particular driver are not formalized.

An initial attempt to apply the two **beta** equations to a
collision at arbitrary closed tags missed the possibility
that one colour occurs in a tag of the other. Using the full
one-colour changes before the cuts and the weaker implication
(2) is essential for the injection conclusion here.

The result does not characterize all the fixed points inside
an eventual component. Even there the state can retain arbitrary
unobserved computations. The remaining question is whether
the first alternative is forced when the fixed classes differ
**inside** the same productive component, or whether that case
can carry a finite example. There are also operators with no
productive outputs at all. The argument does not change the
status of [Q001](../../research/questions/Q001.md).
