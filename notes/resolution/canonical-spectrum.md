# Prescribing the number of answers supplied by fixed-point combinators

24 December 2026. [Question and scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8021608646).
Ordinary argument in pure untyped λβ, with capture-free substitution. Part of the
investigation of [TLCA 25](../../research/problem.md). Everything is up to α.
No η rule is used.

**Question.** Can we separate Curry's choice from every other open choice at
one closed operator, and decide the split from the symmetric equation alone?
This is the unproved hypothesis in [A133](../bare-seed.md#6-exactly-two-answers-on-a-family-of-choices).
Can one prescribe the entire count on these choices? What happens on arbitrary
closed solutions at the very same operator?

**Plan and falsifiers.** Try a family of recursive calls with two normal halves.
Detect a call by bounding the delay before it appears, then exclude all
undetected calls by a literal list. Failure of the bound under arbitrary
reduction, an untested divergent subterm in a half, or a meeting of the listed
terms with a protected call before the list opens would defeat the argument.
Check the full fixed set separately. The tests below use only syntax and
finite proofs of conversion, never a β-inequality oracle.

## 1. Statement

Let U = Ω = (λx.x x)(λx.x x), V = Ω Ω. For a closed program Y
consider three promises in increasing generality.

1. Y f =β f(Y f) at a fresh free f.
2. Y t =β t(Y t) at every closed t.
3. For each of t = U,V there exists an integer p ≥ 1, possibly different
   for the two inputs, with Y t =β tᵖ(Y t). Here tᵖ denotes iteration.

There is an effective sequence Y₀,Y₁,… satisfying 1, starting with Curry's
combinator. On promise 3 it is decidable whether Y f =β Yₙ f for **any** n,
and in the affirmative case one can recover the unique n. In particular
the answer to the last question in [A133](../../research/approaches/A133.md)
is yes. The open test concerns Y f, without inferring Y =β Yₙ by η.

Given **any computably enumerable** set W of natural numbers, we can make
one closed C with the following table. Here Θ is Turing's combinator.

* If Y f =β Yₙ f and n ∉ W, then Y C =β Yₙ C.
* In every other case satisfying 3, Y C =β Θ C.
* The exceptional values are pairwise β-distinct and differ from Θ C.

Consequently the images on **each** of 1, 2 and 3 coincide. They consist of
fixed classes and have size 1 + |ℕ ∖ W|. This includes any prescribed positive
finite size by keeping an initial segment. The construction is uniform in
an index for W, even when its complement is not enumerable.

**Limit.** Each C itself has countably infinitely many other closed fixed
classes. Even allowing every productive open specialization misses those
classes. Thus arbitrary finite counting on fixed-point combinators, including
ones that satisfy their law only pointwise, does not by itself answer TLCA 25.

## 2. A family with a visible last argument

Use K(X) = f X. We also use the cell K(X) = λb.b X with b fresh for X,
and for the depth bound K(X) = Ω X. Set I = λu.u and write [I]ₙ
for n separate arguments. Define normal halves in the first two cases.
In the last case the only reductions within a half are Ω stutters.

    δ   = λz.K(z z)
    p₀  = δ
    Aₙ  = λa b₁…bₙ c d₁…dₙ. d₁(d₂(⋯(dₙ δ)⋯))      (n ≥ 1)
    pₙ  = λx.x Aₙ [I]ₙ x                              (n ≥ 1)
    Dₙ  = pₙ pₙ
    Yₙ  = λf.Dₙ                                       (using K(X) = f X).

When necessary distinguish the left and right copies by L,R. For n ≥ 1
the weak head calculation through the first cell is

    pL pR → pR AL [I_L]ₙ pR
          → AL AR [I_R]ₙ AL [I_L]ₙ pR
          →* I_L(⋯(I_L δL)⋯) pR
          →* δL pR → K(pR pR).

The first n+2 inputs of AL are ignored. Its last n receive the identities
from pL. In particular the *outermost last operand* remains pR until
δ consumes it. At each stop after the first and before exposure the operator
is β-equal to δ. For n = 0 there is just the final step.

The same boundaries hold for arbitrary reduction, with stutters ignored.
After the initial opening work is confined to the operator until it is a
binder. The head pR applied to AL must contract before anything else in
that operator. The body of AL first ignores its unused parameters, then
receives the identities in order. With some d's still pending, reducing
one or more identity applications under the remaining binders just drops
that many identities. There are exactly enough inputs to reach δ, and
without them all the operator of the last application cannot be a binder.
Equivalently the first binder reached by the operator on its weak head
path is δ, already normal up to stutter, so exact weak head factorization
forces that binder in any reduction reaching one. Only then can the
last operand be consumed. No step in an exposed cell changes the cell
apart from a stutter. A partial opening can always be finished.

Thus every reduct of Dₙ further reduces to Kᵈ(Dₙ) for some d ≥ 0. For Ω,
a pending operator is a half or convertible to δ and hence cannot be Ω.
For the other cells a pending application cannot have the exposed head
either. At a common reduct of two D's strip the common exposed cells.
The remaining right operand is literally the respective p, so n is unique.
For f, Θ f differs from every Dₙ. Write Θ = H H, H = λh g.g(h h g).
Before exposure its head walk has last argument f, and every later
comparison of exposed heads gives a smaller comparison of the same terms.
The pending operands f and pₙ cannot meet.

## 3. Bounding the first literal return

Suppose X =β Kᵖ(X) for p ≥ 1. A display of n at depth d means an
actual reduction to Kᵈ(Dₙ). We give a computable bound independent of n
such that if X =β Dₙ there is a display within the bound. There is no
requirement that the supplied conversion orient towards an unfolding.

We use two syntactic lemmas of the earlier
[cell test, §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/splitting-heads.md#4-computing-the-depth-bound).
We spell out the applications because our opening may take many steps and
has an intermediate operator with erased arguments.

By confluence, find ordinary reductions

    X →* T,             X →* Kᵖ(T),                  (a)
    T →* Z,         K²ᵖ(T) →* Z.                     (b)

In (a) join X with Kᵖ(X) and use as T the literal tail on the cell arm.
Then T is periodic too. If X =β Dₙ, so is T. Confluence and §2 give a
display of T. Choose the **minimum** depth d for this n from T. Every
display from Z has depth at least d+2p by (b) and rigidity of those
first 2p cells. There is no collision between a cell and a naked Dₙ.

### Two small binder histories

Give the nodes of T distinct preorder numbers, operator before operand.
Use the ordered history rule of
[§92, (219)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#92-one-history-for-all-later-choices-of-proof).
For a contracted application with word a and binder word b, prefix every
copy inserted at a variable with word v by v A[b]. Prefix the result
root after substitution by a R[b]. Count numbers and brackets including
all contents. Take h to be at least one and the maximum size of a
contracted **binder** word on the T arm of (b).

Project that arm across the chosen display of T by residual squares. In
a square for two distinct redexes the outer one persists across inner
work, and an inner one in the argument is copied once per retained
occurrence. Disjoint redexes commute. For coincident steps do nothing
on the other sides. These rules give the same ordered histories by
substitution and concatenation. Crucially a residual of a redex keeps its
binder word. A prefix on the whole redex changes only its application.
Iterate the squares (developing the finitely many residuals of the
crossed steps). Every contraction on the projected arm has a binder word
occurring on the original arm of (b).

The endpoint is a reduct of Z and of the depth d display. Finish a partial
opening if necessary. Since the resulting depth is at least d+2p, the
projected arm itself must have **started** the first two openings. The
first contracts the displayed left binder. In the second the contracted
operator binder contains the whole original right binder history. Indeed
the right copy passed as the last operand in §2 remains intact and supplies
the operator in the next pR pR, even when earlier copies have been used or
discarded. For n = 0 use the same observation at the substitution for z.
So the two displayed binder words each have size at most h.

### Repairing the operand edge

We use the old-edge argument of the cell test. Starting at T, renumber
the current source afresh after each step. If an innermost bracket in
either terminal binder word encloses a single number b different as a
word from the first binder word, contract that source redex. Indeed
a singleton binder at a contraction has retained its original parent
application and side, so the redex is present at the source. Project
across the display. This step cannot open its terminal because its
binder word differs. Nor can it change either displayed binder, since
work inside a half can only stutter at Ω. Thus we still have a depth d
display. After renumbering, the sum of the bracket counts on the two
binders strictly decreases. Substituting the one-step histories for
the fresh numbers recovers the old words by the square rule. The
contracted number b still occurs in them but is no longer the final
number of any node after that step. It can only come in through a
history containing a bracket.

When the test stops, the first word is a singleton c (otherwise apply
the test to it). Its redex survives from the current source, and the
right binder contains no innermost bracket on any number different
from c. By the immediate-child case of the
[clean position lemma, §93 (224)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#93-a-literal-recursive-call-in-every-spelling-after-bounded-work),
this binder retains the original right edge of that application.
The lemma permits exterior substitution and duplication of the redex.
It applies to the binder itself because the single child edge from the
application has a clean child. No cleanliness of the body is needed.
We have reached some Y in at most 2h individual reductions from T with
a path Y →* Kᵈ(Dₙ) along which this final operand edge is old.

### Comparing the two delays

Append exactly the same repaired display to the two copies of T in (a).
Use the [noncrossing lemma, §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/gate-intervals.md#1-noncrossing-without-a-normal-form).
Start with zero node weights, add the variable weight onto a substituted
root and the application and binder weights plus one onto the result.
Continue to a common endpoint with **equal weights**, by the labelled
diamond. Finish any partial opening and expose enough further cells that
the last terminal on each arm has opened. We now have a common display
of depth at least d+p.

On the path to its terminal right binder give width one to the edges
entering the tails of the first d+p cells, zero to all other right
application edges. These widths are separate from the node weights.
On projecting backwards through an insertion the old operand edge
receives the sum along the body to that occurrence, retaining the
suffix in the operand. The lemma says that the intervals obtained by
laying out successive widths starting at zero on any two such projections
never cross strictly.

Here one whole opening collects the new cell width and the new terminal
operand width on the **old terminal operand edge**. In the last step
δL pR the path enters the right z of z z. Work before that step inside
the operator never touches the final right edge. Undoing the initial
step for n ≥ 1 takes the last x in x AL [I_L]ₙ x straight back to the
operand. This is the reason for placing δ inside the identity chain
and passing pR last.

At the two displays the terminal operand edges therefore have width p
on the short arm and zero on the long one. Above that edge the copies
of the d cells agree, with p extra initial units on the long arm.
Projecting back to the two copies of Y, those p final units on the
short arm stay on the intact operand edge. Above it the path in Y is
identical on both arms. Its widths sum to d and each interval is shifted
by p. A width larger than p would cross its translate. Writing r(Y) for
the maximum number of right application edges on a syntax path gives

    d ≤ p r(Y) ≤ p max { r(J) | T → J in at most 2h individual steps }.

The last maximum is over a computably finite set, using canonical binder
names or de Bruijn syntax. This bounds a display from X by (a). No
efficiency claim is made. The computation can start with just the
promise, searching for (a) and (b), or with a particular certificate.

## 4. Deciding the shape within the bound

Use K(X) = f X or K(X) = λb.b X here. A term is productive for K if it
can expose arbitrarily many successive such cells. In the binder case it
suffices for the successive *headers* to be λb.b with one argument, which
may contain outer names. A periodic term is productive. In either case
productivity is β-invariant by confluence. At each depth on the weak head
walk we see the cell, opening the abstraction with a fresh name if needed.
Its unique argument is productive again. Use
[exact factorization](../../formal/FrontierResearch/WeakHead.lean#L284)
at the root and at the opened body. A display of positive depth must be
available, one cell shorter, from that very argument.

Before reaching a cell at the current depth, consider every naked redex
(λx.P) Q on the weak head walk, meaning that there are no trailing arguments.
By the same factorization a depth zero display exists exactly when some such
stop has both halves reducing to pₙ. For the necessity, in a restricted
suffix the head and the number of pending arguments cannot change. For
sufficiency just reduce inside the two halves.

Use head normal forms (HNF), keeping all binders and testing exact arity.
The operator at such a stop must have a HNF since the application is
productive. Indeed head divergence persists on substitution and application.
The HNF of a half determines the possible n. For δ it is λz.f(…) or
λz b.b(…). For n ≥ 1 it is λx.x with n+2 operands. In each case test the
binder count, variable and arity. If there is a possible n, compare both
halves with this finite normal target by computing open HNFs fairly down
the finite tree of arguments. At a mismatch reject this **stop**. If
everything matches, accept n. This checks full β normal forms without η.

Here is why a local search cannot run forever. Assume it does. Of the
finitely many requested HNFs, reduce each terminating one to its matching
head with its children left as further subproblems. This gives simultaneous
partial copies of pₙ with one or more missing subtrees, each a term without
a HNF in its own open context. Use the tree whose nodes are whole heads
with their leading binders and argument counts. In the literal product of
the two halves **every node is demanded** by the successive head walks
to the first four cells.

* For n = 0 the left δ produces the first head. The left z in its tail
  supplies the operator for the next call. The right z supplies its
  operand, itself used as operator in producing the third head. This
  uses the right δ at the second head and both z's in its body thereafter.
  To force both z's in the right copy when n = 0, allow the **fourth**
  head as well.
* For n ≥ 1 the two x heads are used at once. The left A head and each
  successive d head apply the corresponding left identity, so each I
  body and the left δ must supply a head. The last x of the left p
  supplies the right copy to δ. Both z occurrences are used in reaching
  the next cell, one as the next operator and the other as its first
  argument, used as operator immediately. In this next opening it is the
  right copy's A, chain, identities, final x and δ that are used. Its
  two z's are demanded in the following opening. The unused inputs
  AR and [I_R]ₙ of the first A therefore do not leave unchecked holes.
  In the binder variant the walk opens each cell and seeks the b head.

More precisely, follow the literal computation up to first demand of a
missing node, treating omitted subtrees as opaque. Equivalently replace
each such subtree by a fresh inert variable and stop when one is head.
The preceding steps still work with the real subtrees, since they never
inspect one at its root. At that position the omitted term, with some
substitutions and possibly additional arguments, would have to yield a
HNF. This is impossible by head standardization. The argument applies to
a missing argument used as a function even if it admits some leading
abstractions before divergence. This contradicts productivity of the
actual product. Thus fair comparison always finishes at a productive stop.
The fourth cell is a uniform safe bound on this demand argument.

Run these tests down to and including the depth of §3. They decide the
claim on a periodic input. For f the case n = 0 alone answers A133.
For the closed cell this also decides equality with the corresponding
recursive calls given just the symmetric equation with λx b.b x.

## 5. Two inert tests instead of an open equation

Write M(f) for an expression with at most f free. Use the two periods of
§1 for M(U), M(V). One may find the exponents and conversions by dovetailing.
By the [two-test argument, §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/closed-choices.md#2-why-the-tests-can-be-repeated)
M reaches f Q by weak head steps and Q satisfies both tests. To recall
the proof, M(U) reduces to Ω R by confluence. Lift this reduction with f
free by [inert substitution](../../formal/FrontierResearch/Probes.lean#L79).
The operator at the lifted endpoint is f or literal Ω. In the latter
case M(V) has a reduct Ω S, which cannot equal V T by cancellation and
Ω ≠β Ω Ω. Both tests cancel their arguments, hence the periods pass from
f Q to Q. Iterate to prove productivity at f.

If M(f) =β Dₙ, then M(U) =β Dₙ[U/f]. Apply §3 at K(X) = Ω X, computing
the bound from the period at U. A display within this bound lifts to a
reduct of M(f). Its only possible differences from fᵈ(Dₙ) are literal Ω's
in place of some of the displayed f's. Indeed a marked copy must be a whole
occurrence of Ω and the prescribed term has no others. A literal Ω in the
prefix prevents the corresponding unary head. One in the left δ prevents
the next head and one in the right δ prevents the one after that, by §2.
Productivity excludes each case. Thus the same bound applies at free f.
Now use §4 on **M(f)**. No attempt to normalize arbitrary subterms at Ω
is necessary. This proves the decision result of §1, even on promise 3.

## 6. Preserving the calls at a literal list

We now specialize f to the [C021](../../research/claims/C021.md) classifier
C = λx.L(x) with arbitrary closed list parameters. L is the **literal**
output abstraction. Use its notation

    T* = T[C/f],     δ# = λz.L(z z),     Bₙ = pₙ# pₙ#,

where # replaces δ by δ# inside the half. In particular Dₙ* →* Bₙ,
Bₙ →* L(Bₙ), and Bₙ is fixed. It is important to inline the occurrence
of C in δ#. The first binder on the weak head path from Bₙ is L(Bₙ).
Before that, the last operand is pₙ# at every stop, and its operator
is initially pₙ# and afterwards β-equal to δ#. This follows from the
literal head calculation of §2. There is no assumption of normality of
these specialized halves.

We will use the following facts of [A133 §4](../bare-seed.md#4-two-tests-on-the-literal-classifier).

* C with any number of arguments has no HNF. With zero arguments it begins
  with two binders. With one it exposes L, a single binder with an infinite
  weak head walk in the body. With two or more it has an infinite weak head
  walk even outside binders. The list stages do not inspect their payloads.
* For fresh z, L(H) =β L(z z) implies H =β z z. Extra free variables
  are harmless. In the [payload comparison](../../formal/FrontierResearch/Payload.lean#L156)
  the normal payload z z cannot originate in any closed literal end. Keep
  all extra names distinct from the exposed stage and body names throughout.
  This also proves C ≠β δ# by applying to z.
* An HNF at T* lifts to an open HNF at T with the same binders, head and
  arity and corresponding specialized children up to β. Indeed the open
  head walk can neither diverge nor reach f as head. The latter would use
  C with some number of arguments. Other head variables persist. Use
  confluence for the arguments. In particular equality of T* to an
  f-free normal form lifts to T by recursion on that form.

### One half, allowing local parameters

Let W have free names among f and any finite list of extra parameters.
Suppose W* =β δ# and W[ρ] R is productive at f for some substitution
of those parameters and some R. Keep f free. Then W =β δ.

Indeed W must expose a binder. Endless weak head steps and a parameter
head are impossible by W* =β δ#. A head f with positive arity has at
most one initial binder after specialization, whereas δ# has two. A bare
f is excluded by C ≠β δ#. Expose λz.P with z fresh. Now P* =β L(z z)
and the installation of ρ and z := R in P is productive. Endless head
steps persist under installation. A binder would remain a binder there.
A parameter or z head would persist at P* and have a HNF. Thus P exposes
f H, with exactly one operand by productivity after installation. The
open payload test gives H* =β z z, and normal form lifting gives H =β z z.
This proves the assertion. The argument allows the installed arguments
to contain f. We use simultaneous substitution with the usual freshening.

### The two specialized operands

Suppose S R is productive, R* =β pₙ#, and S* is convertible to either
pₙ# or δ#. We claim S R =β Dₙ.

When S* =β δ#, the one-half test gives S =β δ. Hence S R =β f(R R)
and R R is productive. In the other case n ≥ 1 and S* =β pₙ#.
By lifting HNFs to the open term down to the last δ# slot we obtain

    S =β λx.x A [I]ₙ x,
    A = λa b₁…bₙ c d₁…dₙ. d₁(d₂(⋯(dₙ W)⋯)),       W* =β δ#.

W may depend on **all** the displayed local variables, including x.
The same partial shape holds for R with its own last slot. Contract
S R using those two shapes. As in §2 the first n+2 inputs of A fill
a,b₁,…,bₙ,c and the final n fill the d's with identities. Even if W
uses all the inputs, the result after the identity chain is W[ρ] R
for this installation (including x := R). No input is required to
normalize. It is productive, hence W =β δ by the previous paragraph.
Thus S =β pₙ, and again S R =β f(R R) with R R productive.
Apply the same **left-half** conclusion to R R to obtain R =β pₙ.
This proves the claim, including n = 0 by the first case.

### An early meeting

Let T be productive at f, with at most f free. Suppose T* and Bₙ
have a common reduct which is an application. Factor the Bₙ arm by
[weak head factorization](../../formal/FrontierResearch/WeakHead.lean#L284).
It stops before L(Bₙ), with only internal work afterwards. In particular
the final operand is convertible to pₙ# and the operator to pₙ# or δ#.
These statements concern the whole outermost application even at a
stop with many pending arguments.

The T* walk follows the open T walk to f Q, then C(Q*) → L(Q*).
It cannot stop at C(Q*), because C differs from δ# and also from pₙ#
for positive n (the latter has a HNF). At any earlier stop it is
(S R)* with S R productive. Internal work at the stop gives exactly
the hypotheses just proved for S R, so T =β Dₙ. This deals with a
meeting before the first abstraction without assuming separation.

## 7. The actual program and descent

Take as default Θ f. Enumerate all M(f) passing the two tests of §5
except those equal to Dₙ for n ∉ W. This is computably enumerable.
For an accepted n wait for its emission in W. Interleave all trials
and use the default at invalid indices. A finite record checked at
one index can supply the two conversions, the terminating decision
trace, and if needed a finite W witness. At index zero use Θ f,
which passes both tests and is distinct from all Dₙ by §2.

Use the [literal implementation of A133 §6](../bare-seed.md#6-exactly-two-answers-on-a-family-of-choices).
Explicitly take

    t₀ = λz g.z,      s = λu z g.g u,      tᵢ₊₁ = s tᵢ,      d = λu.t₀,
    E = Θ (λe t.N t Cₑ),       C = C_E.

Cₑ is the literal classifier with list parameter e and these s,d,t₀.
N tᵢ f is convertible at free f to entry i. Such a closed N computes
the finite trial on a Scott index, compiles the returned open term into
an application tree on S,K,f by bracket abstraction and interprets the
tree by recursion, with f supplied as a variable. This needs no quotation
of C or test on a λ-value. The literal ends E tᵢ and E (d tᵢ) reach
(N t f)* by a weak head prefix, t the respective last argument.
All earlier stops still have that t last. Its normal form has two binders
and a variable head, whereas p₀# has no HNF and each other pₙ# has a
single leading binder and a variable head. Thus an early stop at
an end cannot meet any pending Bₙ. From the end of the prefix onwards
the open program N t f is productive, passes the tests and is distinct
from every Dₙ with n ∉ W.

Fix any n ∉ W. Compare Bₙ with the following rivals.

1. Every T* for productive T with T ≠β Dₙ.
2. Every literal end.

No common reduct can be an application by §6 and the prefix check.
Any abstraction reduct of a rival is a reduct of L(Q*) for another
rival Q*, at that **exact** endpoint. Indeed factor through the first
abstraction just described. The next open tail Q is productive and
if Q =β Dₙ then f Q =β Dₙ, which was excluded. The analogous first
abstraction on the Bₙ side is L(Bₙ).

If there is any common reduct with any rival, choose one of minimum
syntax size. It must compare L(Bₙ) and L(Q*). In the
[C021 comparison](../../formal/FrontierResearch/Links.lean#L140)
give literal Bₙ weight one and all rivals weight zero. These are
disjoint already by the application case. All list links have two
rival ends. Every smaller join preserves weight by minimality.
The comparison forces equal weights at Bₙ and Q*, a contradiction.
This proves both unlistedness and

    T* =β Bₙ   iff   T =β Dₙ         for all productive T and n ∉ W.

In particular the protected answers are distinct from each other
and from Θ C. For any passing M in the enumeration, expose f Q.
Q passes again and is also enumerated up to β since Q =β Dₙ would
imply M =β Dₙ. The list link for Q gives

    M* =β C(Q*) =β C(Θ C) =β Θ C.

This argument does not require that a passing M be a fixed choice at
all closed inputs. It proves all inclusions in §1, since each Yₙ and
Θ already belong to the smallest family.

## 8. Why the full count is still infinite

The [missed-class argument of A133 §7](../bare-seed.md#7-the-fixed-classes-missed-by-the-enumeration)
applies. Every abstraction reduct of every literal end factors through
L(Q*) for a productive Q by the proof above. This holds even for the
two-test version of the enumeration. In the notation L(X) = λa.J(a X)
that argument uses

    H(Y) = λa.J(Y a),       R = λr t v.v H(r r t),
    Pᵢ = R R eᵢ,            Zᵢ = H(Pᵢ),

where eᵢ is the normal tag λu.u(u(⋯u)) with i+1 occurrences of u.
The call Pᵢ a produces a Zᵢ, so Zᵢ →* L(Zᵢ).
A133 §7 follows that particular list payload, including its **pending**
application to a, through the stage and tail comparisons. Its strict
descent separates all the Zᵢ and excludes every productive specialization.
This is the step needed to assess the whole fixed set. Countability
gives the matching upper bound. In particular keeping only n = 0
produces two answers on every family of §1 and still infinitely many
other closed fixed classes.

The next question for a finite example is whether one can include
these other spellings, and in general every closed solution, in the
decision and listing while preserving separation. A finite enumeration
certificate for an open choice alone cannot justify that coverage.

## 9. Checks and provenance

Draft base c9664c9e257c9af7208643b5ca891331cda1f1d9. The question about a
computable delay and the comparison with the closed unary cell arose in
the fifth parallel investigation of the infinitude route. The uniform
argument here uses the earlier ordered history and interval proofs at the
pinned revisions linked in §3. It does not settle a suggested **linear**
upper bound in certificate size. The unrestricted negative control and
the implementation of the list are from A133. C022 and A133's earlier
results remain valid. The presentation assumption on the decision step
in A133 §6 can now be dropped. This is a draft answer to that outstanding
step and does not change the target of Q001.

* Python 3.12.5, deterministic, no random input. Run
  `python3.12 -B experiments/resolution/canonical_spectrum.py` from the
  root. For n = 0,…,8 replace **each syntactic subtree** in either half
  in turn by a neutral symbol, a stronger test than the HNF cuts needed
  in §4. The closure machine reaches the symbol after 0,1,2,3 complete
  cells in respectively 395,293,35,1 cases at f and 404,302,35,1 cases
  at the binder. In both tests the last case is the right z of the
  right δ at n = 0. No cut survives the fourth cell. A separate de
  Bruijn enumerator visited 233 pending terms and 317 distinct nontrivial
  transitions per cell type, including under binders. It also checked a
  stutter in each pending term for Ω. All first exposures agreed with
  the literal targets. An initial test harness used multi-character
  names with a helper taking a sequence of single characters, then
  assumed that every contracted operand was closed under the binders.
  The failing assertions led to single-character names and full shifting
  of free indices for open operands. These are bounded checks only.
* The Python source SHA-256 is
  `3f73c8c27b2e93ca853869d05b47928ea3ebe2d432dcb6cd51622d517163bd82`.
  It imports the existing closure machine in `rigid_carrier.py`
  (`e722720eaf15e176342251148d331779ce7da755e728778dfa2f22b55344389a`).
* Lean question. Do n = 1,2 give the required literal operator path
  with δ# supplied by substitution? Does **any** such path suffice
  for the pending comparison and the minimal-join argument of §7?
  In `formal/`, after `lake build FrontierResearch.BareSeed.Descent FrontierResearch.ClosedChoices.Peel`,
  ran `lake env lean --stdin` with the external `SpectrumProbe.lean`
  (SHA-256 `edca98fb0400068f57c7924c8c0592a2a235325f1e70f8e83cdecca9055b568a`).
  Lean 4.33.1 passed. `one` and `two` check literal weak head paths with
  a variable in the last slot. `realize` instantiates it for arbitrary
  list data. `classify` and `fix` check pending endpoints and fixedness,
  and `apart` uses the actual `Links.read` with the hypotheses of
  `Rivals` (both ends included, early exclusion, exact late factorization).
  Initial induction required generalizing the fixed endpoint and making
  recursive term indices explicit. Final dependency reports use at most
  propext, Classical.choice and Quot.sound. This leaves the general
  path calculation, the decision proof, verification of those rival
  hypotheses and the enumeration as ordinary mathematics.

**Status.** The claim in §1 is an ordinary proof, subject to review.
Neither the finite runs nor the temporary Lean checks certify TLCA 25.
