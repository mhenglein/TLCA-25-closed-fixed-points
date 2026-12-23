# Testing the argument at a buried recursive call

23 December 2026. #149 and #150, base e6ae409. All terms are finite
untyped lambda terms, with only beta conversion. Free names are
indicated. No restriction is placed on divergent solutions.

## Question and first tests

The [earlier example](essential-labels.md) supplies a call at any
requested invariant label, and changing just that call can erase
the moving input. Can a collision of two fixed terms force an edit
where **the argument at the call** is itself a reduct of an iterate
of the input? This would exclude changes which only work by feeding
an unrelated operand to the replacement. It still leaves the need to
dispose of successful edits and to handle general closed operators.

Track whole applications, including steps underneath their binders.
Start at a smallest join of the two operators, and stop each marked
computation just before taking its argument or restart the marking
on the recursive call. An obstruction would be a reduction to a
specified endpoint where this cannot be done. Test the decomposition
in Lean, including the case where a binder is reduced before it
takes its argument. Then check that the cuts at nested applications
work in both orders. Finally test whether the same operator can
pass the earlier test and fail this one. Stop if the extra condition
is automatic from the earlier test.

## 1. The test

Write = for beta equality and →* for reduction. A term needs b if
no reduct omits the free name b. By confluence this respects =.
Fix closed F,B,σ with the following law for a **free** x.

    F x = λa.B a (x (σ a)).                                             (1)

Suppose X is a closed fixed point, X b = c for closed c, each
σ^i b needs b for i ≥ 1 and no F^n x has a closed reduct for n ≥ 1.
The latter follows if there are two different fixed classes, since
substituting any fixed point for x would give that same class.

Use the following family of fixed points, where G is closed normal
and G I reaches the literal right operator λx a.B a (x (σ a))
by weak head steps. Section 5 gives an instance. For arbitrary
B,σ one may always use the alternative in §2.

    L = λd q a v w r.q I           I = λx.x
    C(t) = λr.r L G t (r r)        V(t) = C(t) C(t).

**Collision test.** If distinct closed beta classes t,s give the same
class p = V(t) = V(s), there exist positive i,j₁,…,jₘ with m ≥ 1
and an expression E having only the displayed names available such
that

    E(b, p (σ^j₁ b), …, p (σ^jₘ b)) = σ^i b,
    E(b, c, …, c) loses b.                                              (2)

The occurrences inserted into E can be under binders. Any b in an
insertion remains free. In fact there is a forward version. Choose
one of t,s. In a single reduct of σ^h b, h ≥ 1, select finitely many
disjoint applications, each with operator a reduct of that choice
V(t) or V(s) and operand a reduct of the corresponding σ^j b.
Change **just those applications** to c. After k further shifts,
k ≥ 0, the result can lose b. Here i = h+k. The forward version
retains information about the spelling of the operator.

Thus if there is no (2) for any p in this family, one closed program
injects the whole closed quotient into the actual fixed classes. At
finite count the family is constant, by the
[finite range theorem](../../formal/FrontierResearch/Flexible.lean),
so (2) is required for its common value. The two sides of the test
use the **results** p (σ^j b) and X (σ^j b) = c. In the
[earlier test](erasing-the-shift.md) the operator p itself could be
used at any operands. The distinction persists even if all the
closed values of σ coincide. See §5.

## 2. Operators and the first comparison

A mixed C(t) C(u) takes its first step to C(u) L G t (V(u)).
The next head step and the six arguments to L give G I (V(u)).
Thus the chosen V(t) reaches, by weak head steps,

    λa.B a (V(t) (σ a)).                                                (3)

When B or σ is arbitrary, one can always use instead

    D = λr d a.B a (r r d (σ a)),          V(t) = D D t.

This takes two head steps to (3). Either family will do. In the
first family one should check the head path for G I. Merely
producing the indicated operator by conversion would not give
the prefix needed here.

Take a common reduct of V(t),V(s) of least size, counting syntax
nodes. Use [exact weak head factorization](../../formal/FrontierResearch/WeakHead.lean#L284)
on the two paths. This is a prefix of deterministic weak head
steps followed by work in the head binder and independently in
spine arguments.

For the alternative D D t, any stop before taking t has a reduct of t as last
operand. Matching two such stops identifies the tags. For C(t) C(t)
the initial stop gives the labels separately inside the halves,
while any stop after the first step and before taking V(t) gives
a reduct of V(t) as last operand. Two such later stops contradict
minimality. A half cannot equal V(s), as checked below.

After (3) we have an abstraction and every earlier stop is an
application. When both sides have reached (3), opening the binders
gives a joint endpoint T for

    B b (V(t) (σ b)),                      B b (V(s) (σ b)).              (4)

To rule out a half equal to V(s), suppose they are equal and
apply both to the fresh b. The result has a reduct headed by the
free b, since the half applied to b has that head and the head
persists. Apply the lemma of §3 starting with the single call
V(s) b in generation zero. At that endpoint no surviving mark can
be on the head spine. Its operator is a reduct of V(s), which
reaches a binder, whereas any operator on this spine has head b.
Read the marks at X. This gives a term headed by b equal to X b,
contrary to X b = c. The lemma is independent of this comparison.

## 3. Tracking applications to a specified endpoint

Fix V with the head path (3). In any term mark disjoint calls

    V u_g,                     u_g = σ^g u₀,

where g is the generation, possibly different at each site. No
name in these calls is bound by the surrounding context. This is
automatic in (4) with u₀ = b, g = 1. After an arbitrary reduction
to a **specified** term there are disjoint endpoint marks

    V' w,           V →* V',         u_j →* w

at some generations j. For every sufficiently large N the two
readings below are equal by beta at a fresh name x.

* Read each starting mark as (F^(N-g) x) u_g.
* Read each endpoint mark as (F^(N-j) x) w.

In particular, reading all operators at a single fixed point works.
There can also be several independent starting states with the
same V. For this use distinguish the state and initial generation
of each mark in addition to its current generation.

**Proof.** During a weak head path a marked operator may be part
way along (3), with its state waiting. An ordinary step outside
a mark moves, copies or discards marks whole. In particular a
marked application cannot supply a binder. Work on its operator
follows the specified prefix by determinism. When the state is
taken, mark the new call in

    B u_g (V u_{g+1}).

By (1) this respects the readings whenever N > g. The statement
about exterior steps includes substitution in a body with local
binders. No occurrence of the substituted name can be inside a
mark with the stated freshness property.

For a general path use weak head factorization and do the above
for its head part. Process the rest by induction on the size of
the **endpoint**. At a waiting root mark the remaining work is
inside the operator and the state separately, since no head step
remains. Keep that entire application marked. At any other root
use the strictly smaller endpoints for the two children of an
application or the body of a binder. A variable has no children.
Take the maximum of the finitely many bounds. This argument
allows arbitrary reductions under a binder before an operand is
consumed. It makes no assumption that the supplied path originally
kept marks whole.

This lemma was tested in temporary Lean. The constructor for a
waiting mark retains a prefix and the rest of (3). At the final
mark only the two independent reductions are required. The lemma
does not consume another layer just to finish a partially opened
call. That would give a different endpoint.

## 4. A join forces a change

Take T as in (4) and keep the two markings from §3. Marks on the
same side are disjoint. No opposite marks have identical sites,
since removing their last operand would give a strictly smaller
join of V(t),V(s) than the one in §2. Each operand needs b.
A strict inner mark is therefore in the **operand** of the
other mark, whose operator is closed.

Read the first family at X. Equivalently replace each of its
marked applications by c. The result is equal to X b and has a
closed reduct. Every second mark maximal in the union has become
an application V' w*, where w* is a reduct of σ^h b with just
the indicated first applications changed to c. Do the counterpart
with the two sides reversed as well.

Suppose that, for every such surviving root of either color, every
σ^k w* still needs b, including k = 0. Start the reduction to a
closed term in the first reading with the exposed second marks
reset from V' to V(s), which is possible by V(s) →* V'. Apply §3
on this path with the state at each such mark starting at w*
and the generation carried over from T. There are **no** marks at
its end. Any one would contain a reduct of a σ^k w* and hence b.
The other reading works in the same way.

Choose positive N large enough for both original paths and both
additional paths. In T replace each marked **operator** of
generation g by F^(N-g) x for a first mark and by F^(N-g) y
for a second mark. Keep all operands and make both sets of
changes, including inside the operands. These operator sites are
pairwise disjoint. Write M(b,x,y) for the result.

* At x = X, every first marked application can be replaced by c,
  even with changes at y inside its operand. For maximal second
  marks the argument is now w* up to conversion. Thus §3 on the
  additional path proves that M(b,X,y) has a closed reduct, with
  y free.
* Symmetrically M(b,x,X) has a closed reduct with x free.

By [open perpendicularity](erasing-the-shift.md#4-the-two-cuts)
M itself has a closed reduct. Indeed lift both reductions to
the open term, masking spines headed by the name filled on that
path, then take a common reduct. Each surviving free head would
have to be under a head of another color, impossible at an
outermost free head. The argument includes the common name b.

Now put y = V(s). All the second operators are restored up to
beta with their **current** operands. The first reading of (4)
gives M(b,x,V(s)) = F^N x b. Hence F^N x b has a closed reduct.
Since F^N x reaches an abstraction by (1), we can reabstract b
to obtain a closed reduct of F^N x, without eta. This is a
contradiction.

Thus some w* loses b after k further shifts. Before the changes
it came from σ^h b. Abstract over the sites actually changed
and postcompose by σ^k to get (2). The list of changes cannot
be empty, by the hypothesis on positive iterates. This proves
both versions of the test.
## 5. All the labels work, and none of the required arguments work

There is a single F,σ satisfying the hypotheses with all closed
inputs to σ equal in value. It has both of the following properties.

* For any j ≥ 1 and any expression m(b) of the form d (σ^j b)
  with d closed, a reduct of σ^j b contains one actual V(t) with
  m(b) →* t whose replacement by X lets the entire result lose b.
  This includes all the invariant labels in
  [Removing the argument](essential-labels.md#result). At the same
  operator every eligible Y of [All shift choices](all-shift-choices.md#result)
  passes the earlier observer test.
* Equation (2) fails even allowing different V(t) in all the
  different slots, and even with arbitrary productive choices
  there as specified below. Thus the argument in §§1-4 gives an
  injection at the **same G** for which every label worked.

The example uses a final operand of one of three different forms.
For r = 1,2,3 put

    [x]₁ = λf.f x,       [x]₂ = λf.f I x,       [x]₃ = λf.f I I x.

These are ordinary terms with fresh f. The three types remain
distinct under reduction. They will record the difference between
an actual update and an operand supplied by a program inside it.

### The terms

Use δ = λx.x x, Ω = δ δ, K = λx y.x and pairs ⟨l,r⟩ = λf.f l r.
Put

    D = λd a z v.d d (z ⟨I,a⟩) z (v K),             B = D δ
    F = λy a.B a (y (σ a)).

Thus B a z reaches λv.Ω (z ⟨I,a⟩) z (v K). The argument a
is used outside z. Even B a z for a fresh constant parameter z
needs a. Take a closed solution

    c = λv.Ω (c ⟨I,I⟩) c (v K),                      X = λa.c.

For example take the self-application of λr v.Ω (r r ⟨I,I⟩) (r r) (v K).
Then c ⟨I,a⟩ = c ⟨I,I⟩ by projection, so F X = X.

Use exactly the two enumerators e,E of
[Removing the argument §1](essential-labels.md#1-the-terms).
At each index i we have a unary program e i and a binary program
E i. All unary programs occur. The second program either has a
positive return proof under free f at (E i) f d with d free, or
ignores d and gives an eligible Y at f. Eligibility means positive
periods at Ω and Ω Ω under the respective inputs. Both cases
enumerate every such certified program paired with every unary
program. It suffices to encode finite terms and proof scripts,
checking finite witnesses and using fixed defaults on failures.
Use Church zero o and successor s. As before J(u) is the
[literal list](list-actions.md#a-return-to-a-list) of all pairs
of closed terms. We use both the marked old argument and the
[smaller comparison](../fixed-traces.md#2-two-positions-inside-one-output)
for this normal-generator list. The ends are closed.

Write V_g for the first family of §1 with g in place of G. With
the letters p,t,k',l below standing for literal insertions, define

    P(g,i,k) = M M,       M = λr w.V_g(e i (k (r r w))) w
    T(g,i,k) = N N,       N = λr w.(E i) (g I) (e i (k (r r w))) w
    k + p    = λz.k (p [z]₂)
    p = P(g,i,k),         k' = k + p,
    t = T(g,i,k'),        l = k' + t,
    H_g = λr i k u.p [t [r r (s i) l u]₂]₂
    R(g,i,k,u) = H_g H_g i k u
    k₀ = λz.[z]₁
    S = λg a.[R(g,o,k₀,[J(a)]₃)]₁.

In particular the argument u in the last position of H_g is
used only in the continuation. Its binder does not include g in
the list of operands. Form S# = λj.Ŝ by recursively replacing each
application m n by j m̂ n̂, with j fresh. Finally take

    A = λr d h y a.d δ a (y ((h I) (λi.i r r d h) a))
    G = λi.i A A D S#                         σ = (S# I) G.

The definitions are acyclic. G is closed normal. Its head path
at I goes through A A D S# to the exact F above, with σ literally
as written. Thus V(t) in the list and the operator in §1 really
use the same G. All σ on closed inputs have the same value by J.

Call p **productive here** if it has deterministic weak head
steps to F p' for another such p', indefinitely. This means all
finite prefixes exist, with the specified F at the operator
position. In particular every V(t) qualifies. The other operators
after T takes w qualify too. Use the certified open returns or
the [two-input lemma](../../formal/FrontierResearch/ClosedChoices/Peel.lean)
on the actual index expression, specialize the successive f heads
to G I, and use the exact head steps of G I. This is the same
argument as in [the earlier construction](essential-labels.md#2-why-the-unedited-argument-survives).
The class also includes arbitrary productive open expressions
specialized at literal F. No closure under replacing the entire p
by a convertible spelling is assumed for its head path.

### Where to change a bare operator

At σ^j b expose the outer [ ]₁ with R at input [J(σ^(j-1) b)]₃.
This uses S# I →* S. Call that R term r₀. Take alternately the
P and T operators generated by H_G, writing them as p₀,p₁,….
The even r's are the successive R terms. The odd ones are the
T applications to the boxed next R. With k_{n+1} = k_n + p_n,

    r_n →* p_n [r_{n+1}]₂,
    k_n (p_n [r_{n+1}]₂) = [r₀]₁ = σ^j b.

The prefix programs k_n are closed. To use the equalities inside
a reduction, keep the prefix as actual uncontracted applications
and boxes, reducing only the successive r's. At an even n
corresponding to e i = d, put w = [r_{n+1}]₂. The two steps at P
give V(e i (k_n (p_n w))) w. The label is equal to d (σ^j b).
Advance the two labels to a common reduct t with m(b). Replacing
just V(t) by X discards w and no b remains elsewhere. Odd indices
give the earlier observer for each eligible Y. Replace the operator
at w by a variable and abstract over that variable and b. Its two
specializations at Y F and X give the required iterate and a
constant abstraction. In particular j = 1 suffices.

The operand w has form [ ]₂. The arguments required by (2)
have form [ ]₁. Checking only these displayed occurrences would
be insufficient. The rest of the proof rules out (2) at **any**
positions, even after arbitrary conversions.

### Keeping track of the operands

Use the following rules for finite derivations. It has two kinds of expressions,
called states and processes. A state u has a word w in 1,2.
Concatenation is written on the left. At each state u use a
collection of terms L(u) with the following productions, allowing
arbitrary closed i equal to a numeral and closed k.

    L(u) ::= R(G,i,k,[J(u)]₃)
           | P(G,i,k) [L(u)]₂
           | T(G,i,k) [L(u)]₂
           | p [L(u)]₂                         (p productive here).

The occurrences on the right stand for smaller syntax in the
grammar. A single term may be given more than one derivation.

* The state b has empty word. From u of word w take the states
  σ u of word 1w and [L(u)]₂ of word 2w.
* Every L(u) is a process of word 2w. Also p v for any productive
  p and any state v of **nonempty** word d is a process of word d.

Take all derivations, without identifying convertible terms in
advance. Arbitrary labels and parameters in p are harmless.
Each state of nonempty word starting with r reaches a box [ ]ᵣ.
Every process reaches an abstraction with Ω head in the body.

Here is the complete list of stops relevant for an arbitrary
reduct of a process of word d, using weak head factorization.
In application cases we specify the last operand up to reduction.

1. Before R consumes [J(u)]₃ the operand is that box, with d = 2w
   and u of word w. After consumption continue at the displayed
   P applied to the box on a T application.
2. Before P or T consumes its operand, or before p v consumes v,
   the operand is a state v of word d. When P or T takes its
   argument the result is p v with the very same v and p productive.
   When p v takes v we have B v z with z = p' (σ v).
3. From B v z until z is taken, the last operand is z, a process
   of word 1d. This includes the steps of D δ.
4. After z is taken the result is a reduct of

       λq.Ω (z ⟨I,v⟩) z (q K)

   with the same z. Its separate occurrence as second argument
   of Ω supplies a strictly smaller reduct of z.

In case 4 the Ω and its three arguments persist since δ is normal
and the head contraction at Ω simply repeats it. The initial
three cases are applications with mutually incompatible final
operands, having respectively a third box, a first or second box,
and a binder with Ω head.

**No loss.** All states and processes need b. Minimize the size
of an endpoint losing b. For the process cases just listed use,
respectively, the smaller old input inside J, the smaller state,
or the smaller process. In J a surviving old input is protected by
a fresh variable head under its binder. This also follows from
the [argument on marked copies](all-shift-choices.md#a-test-on-actual-changes).
For b the claim is immediate, and for [L(u)]₂ take the smaller
process. At σ u, before u is consumed take the smaller reduct of
u. After consumption we have a decorated [R(G,o,k₀,[J(u)]₃)]₁.
Remove the extra identity applications as explained next and
take the smaller R. This proves no loss. In particular V(t) (σ b)
needs b whereas X (σ b) does not. This checks both distinctness
and the hypothesis about free powers in §1.

**Decorations.** S# I adds only identity applications I m around
terms m in S, including inside binders. After taking G and u these
are still just decorations. For any reduct of a decoration one
can remove surviving decorations to get a reduct of the plain term
at no greater size. This is the [projection checked earlier](essential-labels.md#2-why-the-unedited-argument-survives).
For two ways of decorating that give a common endpoint, finish by
contracting **all** I m redexes visible or subsequently produced by
this rule alone. There is a unique result. Each contraction reduces
size, disjoint contractions commute, and a nested contraction is
inside m and survives removing I. Thus the two projections give
a common reduct of the plain terms at no greater size.

**Different words cannot meet within either kind.** Minimize the
number of nodes of a common reduct for distinct words over the
two kinds of comparisons together. For states a first difference
of box type or b is impossible by confluence. For two second boxes
use the strictly smaller comparison on their processes of different
words. For two first boxes, before σ consumes u we have an
application with the old state as last operand. Afterward we have
an abstraction because the decoration leaves the outer binder of
the box intact. Two earlier stops give a smaller state comparison.
For two later ones use the common projection just proved and strip
the first box. The two R terms have words 2w and 2w' where w,w'
are the two distinct words before prefixing 1.

For processes the four stops above must match in kind. In case 1
the third boxes give a smaller comparison of J(u),J(u'). By the
[smaller comparison for J](../fixed-traces.md#2-two-positions-inside-one-output)
a still smaller comparison on the old argument gives u against u'
or against a closed end. The second possibility contradicts no
loss. The first contradicts minimality. Case 2 gives the smaller
state comparison at d,d'. Cases 3 and 4 give the smaller process
comparison at 1d,1d'. These exhaust the comparisons. The use of
words here avoids assuming injectivity of σ in advance.

### Excluding even the open equation

Suppose (2) holds, allowing independently chosen closed productive
p for every slot. For a slot with j ≥ 1 write v = σ^j b and
z = p' (σ v), using its first productive step. Its inserted term
p v equals

    λq.Z (q K),                   Z = Ω (z ⟨I,v⟩) z.

The replacement c similarly equals λq.Z₀ (q K), with
Z₀ = Ω (c ⟨I,I⟩) c. Both Z and Z₀ are zeros, terms having no
abstraction reduct. Call a subterm allowed if it has no free
names except possibly b and is convertible to one of these Z
from the insertions. In particular the second operand of Ω in
such a Z is a process of word 1^(j+1), consisting only of ones.

Say an expression is covered if every free b is inside a member
of some disjoint set of allowed sites, with b still free there.
This property persists on reduction. At an interior contraction
the site remains allowed. No site can supply a binder, and no
exterior contraction substitutes for a free name inside it. The
sites can be copied or erased whole.

An E as in (2) makes some reduct of σ^i b covered. To see this,
replace Z₀ in each inserted λq.Z₀ (q K) on the losing side by
a separate free name. The exterior of the path losing b replays
unchanged. The filled terms Z₀ were closed zeros, so they could
not supply a binder, even after internal work. Substitute the
respective Z for those names. This is a covered reduct from the
first expression up to conversion. Use confluence and persistence
to get a covered reduct from σ^i b itself.

But **no state has a covered reduct**. The same holds for any
process with a 2 in its word. Minimize the size of such an endpoint. State roots can never
be allowed, by the variable or box head. Use the same smaller
argument as for no loss, including removal of decorations by
further reduction. For a process its root is not allowed because
it exposes a binder. In stops 1-3 use the smaller argument from
the list, the new process still having a 2 where applicable. In
stop 1 there is a small detail inside J(u). The old copy lies at
a wrapper a u' underneath the fresh binder a. The outer abstraction
is not a zero and every intermediate subterm spanning this wrapper
inside its body has a free a when detached. Thus an allowed site
covering b in that copy must lie **inside** u'. We get a covered
smaller reduct of u.

In stop 4 follow the separate second argument z. Its word has a 2.
The body with all three operands of Ω cannot be an allowed site,
by arity. The prefix with two operands could be one only if its
second operand were equal to the all-ones process of a Z, by
cancellation at Ω. The comparison of words just proved excludes
that. Hence the smaller reduct of z itself would be covered.
This completes the descent and disproves (2).

## 6. Checks and limits

From formal/ use lake env lean --stdin with the temporary inputs
below. Lean 4.33.1 reports just propext and Quot.sound at the two
named declarations.

* AppliedCut.lean, SHA-256
  a3f7f5974ac2247866c587ad0d68f9cdb4764e5a7a58ef98afac1306126591f3.
  AppliedCut.exactEndpoint takes a marked term and **any** reduction.
  It supplies a marking of that endpoint and one bound above which
  all the readings agree by beta. It assumes (3), a sequence u with
  the stated successor, and operators R(g,N) satisfying the one-step
  reading equation for g < N. Use R(g,N) = F^(N-g) x by (1).
  The Lean input uses one sequence. The ordinary extension with a
  separate start per site uses the same induction with an additional
  index for that site carried to its successors.
* BoxedCalls.lean, SHA-256
  5bad4c3763ff1811f471b5ef3581184dc78bed473d5bad9af24ba3805e2500e4.
  BoxedCalls.stops assumes the first head prefix to F p' and uses
  the displayed D, B and F of §5 with arbitrary σ. For any reduct
  of p v it checks the last operand v or z before exposure and the
  surviving occurrence of z under the binder after exposure.
  The extra first case for R precedes this lemma.

These are checks of specific lemmas. The two erasures, the use of
the list comparison, the word descent and the count are ordinary
arguments. No independent review or full formalization is claimed.
The examples and claims about the weaker tests are unchanged.
The new obstruction rules out a finite count even for some shifts
where every bare-operator test in the earlier notes succeeds. A
successful (2) by itself does not give a single join of (4). Can
one realize (2) for the actual arguments of a joined pair while
retaining a fixed X losing b and all positive shifts needing b?
An arbitrary closed F need not have (1). The
[original problem](../../research/problem.md) remains open.
