# Several tests on a token

23 December 2026. #149. Base 383ac93. Pure lambda beta on all finite
terms. Test whether a finite count still forces joint compatibility
of the outputs on arbitrarily chosen semantic inputs when the
models allow several arrows per token. This removes the permutation
argument in [Least probes](least-probes.md). First require one such
model to transmit a conflict through the least term U of ordinary
webs. Then check soundness in the presence of recursive tokens, the
synchronization of arbitrary arities, and whether deleting a loop
from a minimal finite witness forces every offending output to have
a long abstraction prefix. Use temporary Lean for the pumping step.
If the argument works, test the full implication on an operator
admitting both open equations with the same centre. The original
problem needs a dichotomy even for terms evading every semantic test.

## 1. The conclusion

In fact **inserting** a loop proves the following. All interpretations
in this note are in the models of §2. Let f(X) denote application of
the interpretation of a closed F to X. Count its **syntactic** closed
fixed points modulo beta.

If the count is finite, one closed fixed point p and one positive d
work simultaneously in all these models.

* If a legal set Z contains the interpretation of **some** closed b,
  and f(Z) ⊆ Z, then ⟦p⟧ ⊆ Z. In particular ⟦p⟧ is least among the
  interpretations of closed fixed points.
* There is a closed B with B(z,p) = F^d z = B(p,z), as beta equations
  with z free. Consequently if X,Y are legal and each is separately
  compatible with ⟦p⟧, then f^d(X), f^d(Y) are compatible.
* In any such model with an empty-valued closed term, any two
  legal X,Y with X ⊆ f(X) and Y ⊆ f(Y) are compatible, without
  a definability requirement. The same holds for two initial sets
  of backward histories Xᵢ ⊆ f(Xᵢ₊₁).

For the last conclusion take Z to be the collection of tokens
compatible with every member of every Xᵢ. It need not be legal.
What suffices in the first conclusion is that f of **any legal subset**
of Z lies in Z. This follows by applying f to that subset together
with Xᵢ₊₁. The empty interpretation suffices as the start in Z.
Section 5 proves the assertion and specifies the weaker condition
needed in models without such a term. When the test succeeds it
proves infinitude of **actual closed fixed classes**.

The test applies to [the term U](least-probes.md#the-common-lower-bound-and-the-greatest-fixed-point)
whose interpretation in every one-arrow web there is the common part
of all closed interpretations. Write

    K(t) = λw.t             I = λx.x             V = U K(I).

Here and below K inserts a fresh binder. In the new models V can be
made to return prescribed signals. For example, take any expression
M(v,z) with at most v,z free. **If M(H,z) has head normal form with
head z for some closed H, then λz.M(V,z) has infinitely many closed
fixed classes.** All the binders and arguments of this head are
allowed. A second test works for V(G z) even at a buried occurrence
in the Böhm tree of G z. Neither test assumes the existence of a
particular closed fixed point with a prescribed interpretation.
Section 6 gives the construction.

## 2. Models

Tokens are atoms or carry a finite nonempty family of clauses (A,s),
each A a finite legal set of tokens and s a token. The result can be
recursive. The symmetric relation # is irreflexive, and legal sets
contain no pair in #. Sets are compatible if their union is legal.
For two nonatoms t,u require

    t # u  iff  some (A,s) at t and (D,r) at u satisfy
                A ∪ D legal and s # r.                              (1)

This includes t = u. No fixed choice of least or greatest solution
of (1) is required. Relations with atoms can be specified freely.
For every finite legal A and token s require at least one token with
the sole clause (A,s). These are not required to be unique. Interpret
variables by legal sets and use

    X · Y = {s | some t ∈ X has (A,s) with A ⊆ Y},
    λx.M  = {nonatoms t | for every (A,s) at t, s ∈ ⟦M⟧ at x=A}.

Application preserves legality by (1). For abstraction use monotonicity
at the legal union of the two domains in (1). Monotonicity and finite
support for membership follow by induction, taking the union of
finitely many supports in both clauses. Thus application of an
abstraction gives the body at the argument. One direction uses
monotonicity and the other uses finite support and a token with just
the required clause. Induction on the syntax gives substitution.
These facts give full beta soundness, including under binders.

A finite core has all the requirements except the existence of all
single-clause tokens. Complete in rounds, adding fresh tokens with
one clause for missing pairs from the preceding rounds. Keep the
old relations. Relations with atoms can be chosen freely as each
round is added. Relation (1) uniquely determines all other new pairs
from previously known pairs since a new token uses only older tokens.
For a new token against an old one, recurse in the rank of the new
token. The union is a model. Every clause outside the core has a
result of strictly smaller rank. A clause in the core stays inside.

## 3. Probes with a prescribed response to every excess

Use Q_L = λi.L' for a closed L, guarding each application in the
syntax, (M N)' = i M' N', with i fresh. Recurse through abstractions,
leaving variables alone. Thus Q_L is normal and Q_L I reduces to L.
Take n ≥ 1 and a normal numeral N. The following terms use literal
insertion. Superscripts on operands denote that many successive
arguments, so v Tⁿ means v T … T, not iterating T on v.

    J = λd q.d I                       G = λd q.q I
    u = λz.z Q_{K(b)} N                T = K(K(u))
    R(v) = v Iⁿ K(K(v))
    D = λv.v Tⁿ G (v Tⁿ J R(v))
    M = λw₁…wₙ k.k K(D) Q_F           P = D M.

Here every wᵢ is unused. The closed terms M and D are normal. We have

    R(M) = M,          M Tⁿ G = F,            M Tⁿ J = D,
    P = F P,           M Tⁿ T = u,            u T = u,       u J = K(b).

In particular, for **every** positive r and every input A, including
semantic inputs,

    M Tⁿ⁺ʳ J A = b.                                                  (2)

The use of J with an extra I is significant. The guarded code of
K(b) can remain normal even if b has no normal form. All equations
except those mentioning u, b or extra operands work for arbitrary T.

### The two open equations from a collision

Fix n,b. Vary N among arbitrarily long normal numerals λh.h … h,
left associated, with more leaves than in any such subterm of the
other fixed codes and selectors. For two distinct numerals giving
equal P, use [the mark argument](least-probes.md#the-argument-before-its-return).
Here are the changes, spelling out all new stops.

A carrier is M, or

    W Iⁿ K(K(W')),       M_l K(K(W'))     (0 ≤ l < n),
    K(K(W')) K(D) Q_F,   K(W') Q_F,

where W,W' are independently carriers and M_l is M with l initial
ignored arguments instead of n. Thus M_0 begins with λk. A carrier
reduces to M and can expose a binder only as M. The mark is H W
for such a carrier W, where H can be

    D,    W' Tⁿ J,    M_l J (0 ≤ l < n),    J K(D) Q_F,
    (λq.K(D) I) Q_F,   (λq.D) Q_F,           K(D) I.

Binders have fresh names. A mark is closed, always an application,
and equal to P. The carrier and head lists are preserved under
individual reductions up to the exception at D W. In particular the
penultimate stage permits reducing under q before applying it.
Contracting at D W gives W Tⁿ G applied to the new mark W Tⁿ J R(W),
read with one higher generation. The operator converts to F.
No mark can equal or contain one for the other numeral. Its operand
contains M and hence the chosen numeral, whereas no such other
numeral occurs in any of the displayed forms. The extra binders
around carriers, selectors and D all have abstractions inside or
have bounded short bodies.

Start each arm of a finite join with the corresponding generation
zero mark. Track, copy and erase with substitutions. At the endpoint
the two sets of marked positions are disjoint by the numeral test.
Let d ≥ 1 dominate all generations, even on erased marks. Replace
marks of generation j by F^(d-j) x on one reading and F^(d-j) y
on the other, using fresh x,y. Abstract both variables to get B.
Setting y to the common point restores the second marks by fixedness.
The first reading is F^d x, since at a generation change the operator
is equal to F and every exterior reduction replays by substitution.
The other specialization works with the roles exchanged.

## 4. Inserting a loop

Use the completion of a core C of size at most n. We do not assume
that the completed model is finite. We claim

    ⟦b⟧ ⊆ Z and  f(X) ⊆ Z for every legal X ⊆ Z
        imply  ⟦P⟧ ⊆ Z.                                              (3)

Write term letters for their values. If D · M escapes Z, there is an
inclusion-minimal finite A ⊆ M with D · A escaping Z, by an application
witness. Put W = R(A). For arbitrary A ⊆ M one has

    W ⊆ M · Iⁿ · K(K(A)) = A.

The notation K on a set here means interpretation of a vacuous
abstraction. Let L = A · Tⁿ. Then L · G ⊆ F, L · J ⊆ D. Thus

    D · A = (L · G) · (L · J · W) ⊆ f(L · J · W),
    L · J · W ⊆ D · W.

The argument L · J · W is legal. It must escape Z, hence so must
D · W. Minimality gives W = A.

All of A lies in the core. Otherwise a highest positive rank member
of A = A · Iⁿ · K(K(A)) must have come from an even higher member
of A, since every clause outside the core goes down in rank and
every clause in the core stays inside. This is impossible.

Take any y ∈ L. It has a path of n steps starting in A, using
one clause at each step with domain contained in T. The n+1
tokens are in C so some position repeats. Inserting the intervening
nonempty segment a second time gives

    y ∈ M · Tⁿ⁺ʳ = u     for some r > 0.

Different y need not use the same r. Thus L ⊆ u. Now
L · J · W ⊆ u · J · W = b ⊆ Z by (2), a contradiction. This proves
(3). The argument uses **no** single-valuedness of the result of
a token, even with its domain fixed.

### One point and all models

At each fixed n the points obtained by arbitrary T have one class
if the count is finite. Indeed T is an actual argument to a closed
program returning a fixed point at every closed input. The
[finite range proof](least-probes.md#the-argument-before-its-return)
gives constancy. This takes care both of b and of the numeral. Some
class p occurs at unbounded n. At just one such n use two numerals
as in §3 to get B,d. At any finite core take n in the same class at
least the size of the core and then use any desired b. This proves
(3) with p simultaneously for every such completion. The choice of
p need not be computable from F.

### No finiteness assumption on the original web

Suppose a token of p outside Z exists in an arbitrary model of §2.
Keep a finite positive membership derivation for that token. At
every token whose clauses are read in this derivation, whether for
application or abstraction, keep **all** its clauses. Keep all
tokens in their domains and results and all tokens used in the
derivation. Treat tokens whose clauses are not read as atoms. This
is a finite core with the inherited relation. Every selected pair of
nonatoms still has (1) because neither family has been trimmed.

Complete as above, with a projection π back to the original web.
It is identity on the old tokens. Send each fresh single-clause
token for (A,r) to an original single-clause token for (πA,πr).
Assign relations between atoms and new tokens by projection.
Induction on rounds gives exact preservation and reflection of
conflicts by (1), including if projection identifies two tokens.
Thus the chosen domains are always legal under projection.
For every nonatom all its projected clauses are clauses of its
image and conversely. No such condition is needed at atoms, which
supply no application witnesses and are never introduced at an
abstraction. Induction therefore sends membership at any assignment
to membership at the projected assignment. In particular π⁻¹(Z)
has the two hypotheses of (3) in the completion. And the original
finite positive derivation still works there because all clauses
it used or examined are unchanged. This contradicts (3) for p.

## 5. What follows at unnamed inputs

If X and Y are compatible separately with p, evaluate B at X ∪ p
and Y ∪ p. This is a legal result containing both f^d(X) and
f^d(Y), by monotonicity and the two free equations. For histories
as in §1 it suffices to have a closed b compatible with every Xᵢ
and a possibly different b' compatible with every Yᵢ. Apply (3)
with p to the token collections described in §1. Then p is
compatible with X_d and with Y_d. Since X₀ ⊆ f^d(X_d) and likewise
for Y, the initial values are compatible. Taking constant histories
gives the postfixed-set test. The condition about b matters. For
example a token with just the clause ({r},r) at itself r occurs
in every closed interpretation by induction and can be declared
incompatible with an atom. There is no general assumption of an
empty-valued term in this argument.

## 6. Programming through U

The one-arrow obstruction has a genuine gap even inside lambda
calculus. Use literal terms

    J₀ = λy.y (y y)            a = λy.y (y K(K(y))) J₀
    U = a a                    V = U K(I).

Here U is the term of [Graph recursion §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/graph-recursion.md).
In every one-arrow web there and in Least probes, U denotes the
intersection of all closed interpretations, which is also the value
of V. In particular U z at any semantic argument gives a subset of
that intersection. We now arrange for V to transmit a conflict.

### A finite extension

Use [A]r for a token with just the one clause (A,r). Start with a
finite core built in order over atoms, each new token using earlier
domains and results. Optionally start also with two nonatoms

    e₊ = [∅]e₊,              e₋ = [∅]e₋,                e₊ # e₋.

Other than these two, all old clauses use strictly earlier tokens.
Use any old atom conflicts, with atoms compatible with codes.
Let R be any finite legal set from this core. We extend the core
so that in its completion

    R ⊆ ⟦V⟧,                ⟦Ω⟧ = ∅,
    Ω = δ δ,                δ = λx.x x.                               (4)

Keep the old tokens and relations unchanged. Introduce two fresh
atoms b₊ # b₋ with no other conflicts. Use fresh single-clause
tokens, even if a pair already has a code. Put

    x = [∅]b₋            h = [∅]x                  j = [{h}]x
    i = [{b₊}]b₊         k = [∅]i                  q_r = [{k}]r   (r ∈ R).

Then j belongs to J₀ since h returns x on any input. Also k belongs
to K(I), and k # j because i # x. The q_r are jointly legal.

Install four fresh tokens. Each line lists **all** its clauses.

    v  : ({j},v) and ({j},q_r) for r ∈ R
    t  : ({t},v) and ({o},t)
    o₁ : (∅,t)
    o  : (∅,o₁).

Declare every two different tokens among these four and the optional
e₊,e₋ incompatible. Keep each compatible with itself and with the
atoms. Compute all their remaining pairs against the old tokens
(including the single-clause additions above) in the order of the
old dependencies. This works also for an old domain test against a
new token, since it uses earlier old tokens only.

Here is the consistency check on the specified pairs.

* Each v and q_r are compatible since j # k. Therefore the outputs
  of the clauses at v are jointly legal. At t the two domains clash.
  The other self pairs are immediate.
* For t # v use the second clause of t and the first of v. The
  domains are compatible since o against j compares o₁ with x,
  hence t with b₋, compatible. The results are t,v, a declared
  conflict. This checks an equation on relations, without inferring
  an inequality from itself.
* For t # o₁ use the first clause at t, obtaining v # t. For t # o
  it gives v # o₁, which follows from v # t by the first clause of v.
  The same clause gives v # o from v # o₁. Finally o₁ # o compares
  t with o₁.
* Against either optional e use the empty domain at e. Every new
  token among the four has a clause returning one of the four.
  The two e's satisfy their own equations.

Thus (1) holds. Complete this core as in §2. To see t in a, put
y = {t}. Then K(K(y)) contains o, so y · K(K(y)) contains t,
y · (y · K(K(y))) contains v and application to J₀ supplies v
and every q_r. At y = {o}, the first application of y returns
o₁ and the second returns t. This checks both clauses at t.
In particular a · a contains every q_r by monotonicity and beta,
so V contains every r. Equivalently a has the single-clause
witness [{t}]q_r in the completion.

If δ · δ contained s, take a minimal finite A ⊆ δ with s ∈ δ · A.
Thus s ∈ A · A and some member of A has a clause (B,s) with
B ⊆ A. Since the member belongs to δ, B = A by minimality.
Only t has a clause with itself in its domain. Yet t is not in δ,
since on {o} the product {o} · {o} supplies only o₁, not t. This
proves (4), even after completion. For the empty request, keep v's
first clause and exactly the same proof.

### Uses

For M(H,z) as in §1 start with the completion of just the two
recursive e's. Assign z the singleton {e} for each e separately.
Its head occurrence returns e on any number of arguments and any
number of leading abstractions can also return e using the empty
domains. Hence e occurs at M(H,z) in that assignment. In these two
derivations at M(v,z) take the union R of the finite supports used
from H. This is legal. Keep the finite old tokens and all their
dependencies, which is finite by ranks over the two e's. In the
extension (4) the positive derivations replay with V at v. Both
singletons are postfixed for the actual operator and incompatible.
Use §5 with Ω.

More generally if a legal assignment at v, in a web built in this
order, gives incompatible **finite** postfixed sets, only the finite
support for those judgments is needed. The same proof applies.
For instance for V(G z), assume G sends finite legal inputs X₁,X₂
to incompatible outputs at some such ordered web. Take one pair of
conflicting tokens in those outputs and finite supports A₁,A₂ in
the inputs. Then A₁,A₂ are incompatible by monotonicity. Take R
consisting of all [{s_j}]r for j = 1,2 and r ∈ A_j, with s_j the
respective conflicting output token. This is legal since s₁ # s₂.
The extended operator on A_j returns at least A_j, as required.
The [path construction](hidden-test.md#building-the-initial-assignment-from-one-path)
gives the input condition for any finite Böhm path in G z to a head
z. No restriction is put on the other arguments or on normalization
of G. Here 'ordered' means the specified order of construction over
atoms and the optional e's.

This test cannot be obtained just by looking at the original
one-arrow postfixed sets for V(G z). Those outputs lie in the common
part of all closed interpretations on **every** input, so all
postfixed sets are compatible there.

## 7. Scope and checks

There is a stronger formula for the least closed fixed interpretation.
The [new least term](common-output.md) handles simultaneous demands
and arbitrary finite numbers of clauses. It also gives an operator
that evades **all** the tests above and still has infinitely many
closed fixed classes. For an operator admitting the two open equations
centred on a point with sufficiently small interpretations, testing
only the axes cannot contradict finite count. What other information
would force the count in this case is open.

* On 383ac93 with Lean 4.33.1 from formal/ via
  `lake env lean --stdin`, temporary Arrows.lean outside the tree,
  SHA-256 `f0438fbf60202218b72d83c4a5b6e5f1e4201358ab9feaa6dc229d84af641e3c`.
  Arrows.pump and Arrows.noEscape passed, reporting propext,
  Classical.choice and Quot.sound. These check the actual insertion
  bound and the minimal set implication under the application
  inequalities in §4, assuming the finite list representing A, the
  minimality implication, rank and core properties. They do not
  formalize interpretation of the terms, existence of witnesses
  or the passage to the arbitrary web.
* With Python 3.12.5 run
  `python3.12 experiments/resolution/multiple_arrows.py`. SHA-256
  `ec26a2a785b4d525d34fcc893fee8cc8810ad28fe48fc40fb5ebc50bed052388`.
  Direct evaluation verified all specified pairs, all clauses and
  the two outputs in (4) on 360 legal requests from a pool of 11.
  The largest core has 27 tokens. Requesting the two identities
  on the recursive tokens uses 19 tokens and verifies both
  postfixed inclusions and the conflict. The first attempt omitted
  the witnesses [{t}]q_r, so direct evaluation on that incomplete
  core lost some outputs at a · a. The script now includes them.
  Only the ordinary proof above covers the arbitrary request and
  the completed model.
