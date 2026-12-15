# Route C · Repeated delays · 15 December 2026

[Problem](../research/problem.md) · [Issue 151](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151).
The full count remains open. These are ordinary proofs in λβ.

**Results.** A finite count would bound what can be seen in a linear
number of complete developments, even with an arbitrary open observer.
A finite count above one would also force every sufficiently high
**open** power to retain arbitrarily many disjoint closed copies of
one fixed class [even with the input hidden](#what-open-powers-must-retain).
If two solutions have [different weak head trees](#when-two-fixed-points-have-different-weak-head-trees),
an explicit sequence of fixed points is pairwise inequivalent.
A separate argument works when every fixed point has Böhm tree ⊥.
In particular, for arbitrary closed A and G there are infinitely many
fixed classes if, for fresh x,

    F x =β T T (A x) x (G x)             T = λt w u v.t t w v u.

The two fields can swap. G may copy x, erase it or generate arbitrary
programs. There is no assumption that a field can be read by a λ-term.

## Comparing two rates

Write D for one complete development. It preserves variables, descends
under lambdas and develops both children of an application. If the
original function is a lambda, also contract that redex, substituting
the developed argument into the developed body. Leave new redexes
for the next round. In this note →* always allows arbitrarily many
ordinary steps.

For one ordinary step A → B we have B →* D A →* D B. To check the
first arrow, use induction on the step, developing all remaining
children. At a root step, develop the body and each substituted copy
of the argument. For the second arrow use the same induction. At the
root use (D M)[D N/x] →* D(M[N/x]), by induction on M. An application
that becomes a redex only after substitution needs one extra contraction.
In a function child, if a new lambda appears, likewise contract after
the child developments. All substitutions avoid capture.

Consequently D is monotone for →*, and A →* B in r ordinary steps gives
B →* Dʳ A by induction on r. In particular

    A =β B   implies   ∃r ∀j, Dʲ A →* Dʲ⁺ʳ B.                 (1)

Take a common reduct with r steps from B, then apply monotonicity j
times. Only the two exponents differ by a constant. The path **between**
these endpoints has no length bound. We transfer a lower bound on
structure from left to right only when every further reduction preserves it.

For a context C with any finite number of holes,
C[Dʲ A] →* Dʲ(C[A]). For one round develop the rest of the context,
including redexes at the boundaries. Induct on j by monotonicity.
So if A =β C[A], choose c ≥ 1 with C[A] →* Dᶜ A. Induction yields

    C repeated s times around A  →*  D^(cs) A.              (2)

Indeed C[D^(cs) A] →* D^(cs)(C[A]) →* D^(cs+c) A.
Duplication can increase ordinary path lengths without changing (2).

## A clock for any operator

Choose M with at most x free and M =β F x. Replace every original
application L N by i L' N' recursively, then replace each x by a a,
without translating this new application. Call the result M'. Use
fresh names throughout and I = λu.u. For n ≥ 0 define

    V = λi a.M'                   Q = λq i₁…iₙ v j r.I
    J = λa.a Q I … I V I a        Kₙ = J J      (n copies before V)
    bₙ = 2n + 9

J is normal. With P = Kₙ we have the literal equality
D^(bₙ) P = M[P/x]. The first two contractions give
Q Q I … I V I Q I … I V I J. Consuming n+4 arguments of Q leaves
I I … I V I J. The next n+1 contractions leave V I J, then one
gives (λa.M'[I/i]) J. Up to here the contracted redex was unique.
In the final round the body decodes to M[a a/x] by induction on M,
and the outer contraction supplies J. Thus P is fixed. At all earlier
round boundaries the term is an application. Its raw left path (lambda
bodies and function children) contains no T T. Before the last round
every redex on that path has a different operator, and in the pending
body every original application is still guarded by I.

For any context C[z] and fresh x let B₀ = C[x] and
Bₛ₊₁ = (D^(bₙ) Bₛ)[M/x]. Then

    D^(s bₙ)(C[P]) = Bₛ[P/x]     and     Bₛ =β C[Fˢ x].       (3)

For any non-lambda Z, D(U[Z/x]) = (D U)[D Z/x] literally. Induct on U,
taking binders fresh. Variables and abstractions are immediate. For an
application whose left child is not a lambda, it is still not a lambda
after filling, even if the child is x. Develop both children. For
(λy.R) S, the left side becomes (D R)[D Z/x][(D S)[D Z/x]/y]
by induction. Since y is fresh for D Z, this is
((D R)[D S/y])[D Z/x], including when y is absent or repeated.
No condition on the shape of D Z is needed.

Apply this identity bₙ times with Z = Dʲ P, 0 ≤ j < bₙ. Even if
M[P/x] is a lambda, that happens **after** the last round. Regroup
the result (D^(bₙ) Bₛ)[M[P/x]/x] as Bₛ₊₁[P/x] before continuing.
Finally Bₛ₊₁ =β Bₛ[F x/x], proving the second half of (3) by induction.

## Necessary observation bound

With finitely many fixed classes some P is equivalent to Kₙ for unbounded
n. Fix that P. For every positive integer a, for all sufficiently large s,
**simultaneously for every context C**, possibly with other free variables,
**all variable-headed prefixes visible in D^(a s)(C[P]) occur in a reduct
of C[Fˢ Ω]**,
where Ω = (λu.u u)(λu.u u). Start at the root. Read a node only if
it is literally a lambda chain followed by a variable applied to
arguments. Recurse only on arguments of a node already read. Otherwise
stop without looking below it. Thus (λz.I) (u V) shows nothing.

Choose n in the fiber with bₙ > a. By (1) take r with P →* Dʳ Kₙ.
Then C[P] →* C[Dʳ Kₙ] →* Dʳ(C[Kₙ]) for every C, with the **same** r.
By monotonicity and extra developments,
D^(a s)(C[P]) →* D^(s bₙ)(C[Kₙ]) whenever a s + r ≤ s bₙ.
Every step below a read node stays in one of its arguments, so the
entire prefix survives by induction. By (3) the endpoint is Bₛ[Kₙ/x].
No exposed prefix sees inside a Kₙ since it starts with a head redex.
Replacing these copies by Ω keeps the prefixes. Join Bₛ[Ω/x] with
C[Fˢ Ω] to finish. This is a rate condition, stronger than eventual
agreement of all finite observations.

For example take F x =β λy.y (x y) and C[z] = z u for a free u.
Then C[P] =β u (C[P]). By (2) with E[z] = u z as the repeated
context, C[P] exposes s+1 nested u's within c(s+1)
rounds, whereas C[Fˢ Ω] →* uˢ (Ω u) cannot expose the next u by
confluence. Taking a = 2c rules out a finite count.


## A field which moves

Here is a separate sufficient condition for infinitude. It uses the
literal equality (3) directly, without replacing any terms by Ω or
assuming the node has a variable head. Take a
context C such that no reduct of C[x] contains T T on the raw left
path. For example C[x] can be x or x applied to any fixed arguments.
Take Mₕ(x)=C[x] for h ≥ 1 and, for i=h−1 down to 0, put

    Mᵢ(x) = T T Aᵢ(x) Mᵢ₊₁(x) Gᵢ(x)

or interchange the last two arguments. The controls and partners can
use x. Assume C[Fˡ x] =β M₀(x) openly for some l ≥ 1. Here the clock
always uses M = F x. For example F x =β λr.T T I (x r) I works via
C[x] = x I. The displayed result at the top takes C[x]=x and l=h=1.

**Reading a node.** Require a literal T T already on the raw left path.
Failure ends the reading immediately. No preliminary steps are allowed.
Only then perform weak head contractions, stopping just before T T
with exactly three arguments. Every reduct of T T W U V meets this
test. At this stop the two last
arguments are reducts of U and V up to exchange, even if W changes.
This extends the [pair calculation](route-c.md#changing-both-inputs-at-once)
to arbitrary W.

To verify the rule, treat W,U,V as fillings of separate variables.
In the open syntax mark T T as t. Expanding the mark yields
λw u v.t w v u. All arguments off this spine are single names,
each used exactly once, never as a function. A contraction on the
spine merely substitutes one name for another. Thus fillings cannot
supply the operator of a spine redex. They only reduce internally.
With t left unexpanded every such contraction shortens the spine.
Its fully applied form has t and the three names in order up to the
last swap, by induction on expansions and contractions. Expanding t
commutes with the pending name substitutions, then interchanges those
two fields. The stop is determined by unmarked syntax since a pending
lambda contains T T and so cannot be literal T. The calculation applies
to every subsequent reduct as well. For Dʲ of the original node each
field is exactly its j-fold development, because every original field
is developed once per round and transported whole.

**Infinitude proof.** Suppose P =β Kₙ for unbounded n. Set
pᵢ = [Mᵢ(P)]β, so p₀ = pₕ = [C[P]]β. Build a context L from the path
above, using Aᵢ(P) for each control. Use the next part of the path
for the designated child. For the other child keep Gᵢ(P) if its class
differs from pᵢ₊₁. Otherwise use a **second copy of the next part**
there too. At the bottom put the hole. Then L[C[P]] =β C[P] by induction.
These are finitely many mathematical choices, with no computability
assumption on equality.

Every reduct of L iterated s times around C[P] can be read for hs nodes
by the rule above, always choosing a child of the next prescribed
class p₁,…,pₕ,p₁,… . This works for **every** such choice. Apply the
node calculation and induct on the depth. Each eligible child is a
reduct of a designated subtree. If the partner has the same class it
was given the same subtree, so a swap cannot send the reading astray.

Choose c from (2) for C[P] and L. Choose n in the fiber with l bₙ > c.
Use (1) from C[P] to C[Kₙ], obtaining r independent of s. Choose s
so c(s+1)+r ≤ l s bₙ. Then the following are genuine forward reductions.

    L iterated s+1 times around C[P] →* D^(c(s+1)) C[P]
      →* D^(c(s+1)+r) C[Kₙ] →* D^(l s bₙ) C[Kₙ] = Bₗₛ[Kₙ/x]

Thus **every** reduct of this endpoint must support every permitted reading for
h(s+1) nodes. The length of the intervening reductions is immaterial.

In contrast, Bₗₛ =β C[F^(l s) x] by (3). Apply the assumed open equation
s times to obtain a nest with hs designated nodes ending at C[x].
After j whole copies the designated subterm is C[F^(l(s−j)) x].
Join this nest with Bₗₛ **before filling x**. Substitute Kₙ
in the resulting paths. The resulting reduct of Bₗₛ[Kₙ/x] admits a
permitted reading to the terminal field after exactly hs nodes.
Indeed each designated child is still available by the node calculation
on the open path, and has the prescribed class after filling since
F Kₙ =β Kₙ =β P. The terminal field is a reduct of C[x] with Kₙ
then substituted, without reducing the substituted copies. Its raw
left path cannot contain T T. No such pair was present before filling,
Kₙ has none on its own left path, and no T can contain a Kₙ since T
is normal. Thus the reading cannot continue. This contradicts h(s+1).
Each class therefore contains only finitely many indices. Countability
of syntax gives exactly ℵ₀ fixed classes.

The same proof works for T₀ = λt u v.t t v u. Omit the control, use
two arguments at the stop and replace T by T₀ throughout. The clock's
left path still avoids T₀ T₀ until the last round. This covers the
[universal stack example](route-c.md) even without its special tags.

**Scope and tests.** Arbitrary F need not supply a readable path or
an observable prefix whose growth violates (3). In particular a reduction
can keep x only inside a computation without any exposed variable head.
Having a long initial reduction alone proves nothing. For instance
J₀ = I, Jₙ₊₁ = λa.a Jₙ gives Jₙ₊₁ Jₙ₊₁ →² Jₙ Jₙ, all in one class.

Run [clocks.py](../experiments/route-c/clocks.py) with
`python3 -B experiments/route-c/clocks.py`. It compares complete rounds
with inside-out contraction by a named reducer, checks both strip arrows
on small terms, and checks periods and moving fields. The proofs above
do not infer an unbounded claim from the finite tests.

## What open powers must retain

**Ordinary proof.** Suppose 1 < |S(F)| < ∞. There are one fixed class P
and one cutoff s₀ with the following property. Take **any** s ≥ s₀
and context C distinguishing two fixed points, meaning their images
are β-inequivalent. For fresh x, any closed normal A and any k ≥ 1,

    C[Fˢ x] has a reduct all of whose reducts contain k disjoint
    closed subterms in P, each containing both A and a redex.

The witness can depend on all the choices. The cutoff depends only
on F. In particular, even with C the identity, arbitrarily high
normalizable open powers would rule out a finite count above one.
No condition on the Böhm trees or lambda reducts of solutions is needed.

**A clock one can follow through arbitrary steps.** Use local notation.
Let N be a closed normal tag. Guard applications of F as in the first
clock to get Fⁱ. Take Q as before but exchange the last two arguments
supplied by J and use

    V = λa i.i (λz.i Fⁱ (a a)) N        J = λa.a Q I … I V a I
    K = J J                             b = 2n+8
    E(x) = (λi.i (λz.i Fⁱ x) N) I       E(x) →* F x.

Use fresh z. For the last reduction take two developments then one
ordinary root step. The first two steps of K give
Q Q I … I V Q I I … I V J I. The next n+4 consume the first group,
then n+1 leave V J I. Its one step gives E(K). The b terms before
that endpoint are the **phases**. Each is a closed application with
a unique redex and contains J. Each belongs to [K]β, a fixed class.
Equation (3) applies unchanged with M = E(x) since all b phases are
non-lambdas.

**Lifting arbitrary paths.** Write Sⱼ = Dʲ K for 0 ≤ j < b. Use
fresh constants pⱼ interpreted as Sⱼ. Besides ordinary β on this
syntax allow pⱼ → pⱼ₊₁ and p_{b−1} → E(p₀) at the last phase.
Every ordinary step of the interpretation lifts to one such step.
Indeed a redex inside Sⱼ is unique and uses the indicated rule.
For an outside redex, its lambda must already be present in the
decorated term since no Sⱼ is a lambda. Contract there. Interpretation
commutes with substitution by structural induction since all Sⱼ are
closed. This covers copying and erasing under binders. Even in
p_{b−1} U, a step consuming U becomes possible only outside the new
p₀ after the phase rule. Thus induction lifts every finite path.

Now interpret **all** pⱼ by a fixed Z. Ordinary steps still reduce
and phase steps give equalities by Z =β E(Z). Starting with p₀
the replacements therefore always give Z modulo β. Starting with
C[p₀] gives C[Z]. No assertion that individual marks survive is needed.

**A uniform cutoff.** Enumerate the closed normal terms. For each j
use the tag λu.u A₁ … Aⱼ. For this tag infinitely many n share a
fixed class. Some class P is chosen for infinitely many j. Choose
one such tag and two of its clocks Kₘ,Kₙ in P, the latter larger in
syntax size than every phase of the former. Take r with Kₘ →* Dʳ Kₙ
by (1). Fix s₀ ≥ 1 with s₀ bₙ ≥ r. For every C and s ≥ s₀,

    C[Kₘ] →* C[Dʳ Kₙ] →* D^(s bₙ)(C[Kₙ]) = Bₛ[Kₙ/x].

Lift this path from C[p₀] for clock m. Each remaining mark still
denotes one of the bₘ phases regardless of the length of the path.
Other unmarked computation may manufacture arbitrary syntax.
Each marked phase at the endpoint is disjoint from every
displayed Kₙ. It cannot contain Kₙ by size or lie properly inside
Kₙ since Kₙ has no proper redex. So the phases already occur as closed
subterms in **open** Bₛ. Replacing these occurrences by Z and filling
x with Kₙ gives C[Z] modulo β, for every fixed Z. In particular they
cannot all have vanished.

**Changing tags after the cutoff.** For the requested A choose another
of the selected tags containing A. Choose k different clocks in P with
this tag. Each new J contains V, which contains N, which contains A.
Thus every new J is strictly larger than all three, even if A includes
an old J. We compare only the new clocks with each other. Phases of
different chosen clocks cannot overlap. Each contains its own J and
none of the others. Indeed the phases are applications built from J,
V, I and towers of lambdas ending in I. A different J cannot occur in
such a tower or V, or properly inside J by the same inspection.

Number the selected occurrences in Bₛ from 1 to t. At each site i
take a common reduct of its phase and all k new clocks. This exists
by confluence since they belong to P. Reduce to it at that site.
Let Gᵢⱼ be the marks from clock j's path to the common reduct at i.
Group j is the union of Gᵢⱼ over **all** t sites. Replacing group j
alone by Z gives Z modulo β at **every** old site, so after filling
x with Kₙ it still gives C[Z] overall. In any further **open** reduction
the same equation persists by lifting the path for that one group
and then substituting for x.
If any group disappears, the result of that replacement is independent
of Z, contradicting the two distinct images under C. Hence every
group survives, and their phases are disjoint. Finally join this open
witness with C[Fˢ x] using (3). The property persists at the join.

**Boundary.** The theorem forces closed subterms inside an open power.
The input x may still be essential. We have no contradiction for an
operator generating such subterms on its own. Run
`python3 -B experiments/route-c/phases.py` to check the unique steps,
open identities and boundary cases. For constant F every mark can
disappear. A reducible tag can break uniqueness.

## When two fixed points have different weak head trees

**Ordinary proof.** In this case the last section's Kₙ for a single
tag, say I, are **pairwise** inequivalent. The test includes seeing a
lambda with divergent body on just one side. It even suffices to see a
difference under a common open context.

Read a finite prefix from the root. Read a lambda and recurse on its
body, or a variable with its full list of arguments and recurse on any
of them. One may stop at any point. Say a term exposes the prefix if
some reduct has it literally. These are the finite observations of the
Lévy–Longo tree. They persist by induction, so are β-invariant by
confluence. They include finite Böhm observations.

**Two loops.** Write Ω for the self-loop above. Suppose in an open
expression L(a,b) the same prefix is exposed by both L(U,Ω) and
L(Ω,V). Then L(Ω,Ω) exposes it. Here U,V can be any closed terms.

To prove this, relate triples built from identical variables by
componentwise abstraction and application. Also allow arbitrary triples
in which the third and at least one other term are inert, meaning
literal Ω applied to zero or more arguments. The three expressions
are related. Simultaneous substitution of a related triple for a
variable preserves the relation by induction, since substitution
cannot change an inert head. So does one complete development.
Indeed inert terms stay inert. At an application, if the function
triple uses the inert rule, so does the result. Otherwise all three
functions have the same outer constructor, so either all contract
using the substitution fact, or none contract at the root.

By cofinality take the same development count large enough to see
both prefixes literally. The third shows the prefix too. At a read
lambda the inert case is impossible. At a read variable spine follow
the function children to its variable. The inert case is impossible
at every such step because neither of the first two is inert there.
Recurse on the resulting related children. This proves the assertion.

**Applying the test.** If clocks for two distinct n join at R, each
brings a group of phase marks. They are disjoint by the inspection
above (J is always larger than V). Replace the two groups in R by
variables to get W(a,b). Write P for either clock. By marking and
congruence, for every fixed X,

    W(X,P) =β X =β W(P,X)        and        W(P,P) =β P.

For any context H, every prefix exposed by H[P] is exposed by
H[Fᵈ Ω] for all large d. Indeed at round d b it is literal in
B_d[P/x] by (3) and cofinality. No read enters P, a root redex.
Replace P at those holes by Ω and use the open equation in (3).
The same reasoning works with any closed filling instead of Ω.

Now take any prefix exposed by C[X]. Apply this approximation to
H[z] = C[W(X,z)] and to H[z] = C[W(z,X)] with the same large d.
For L(a,b) = C[W(Fᵈ a,Fᵈ b)] the prefix is therefore exposed by
L(X,Ω) and L(Ω,X), using Fᵈ X =β X. The two-loop calculation gives
it in L(Ω,Ω). Replacing both Ω fillings by P preserves it, since
the paths can ignore all internal self-loop steps and Ω cannot supply
a lambda. Thus C[P] exposes it. Conversely every prefix of C[P] occurs
in C[Fᵈ X] =β C[X] by the same approximation. This proves equality
of all fixed trees under C whenever two clocks collide.

**Limit.** Equal trees still allow different β-classes. The two-loop
test fails for an unlocated subterm. With L(a,b) = λu.u a b and
U = V = λp q.p, both sides contain this normal term permanently
at different addresses. L(Ω,Ω) never contains it.

Nor does agreement of weak head trees make erasure interchangeable.
Take P = λz.Ω z and X = λz.Ω I. Both are fixed by λf z.f z and
have the same weak head tree. For fresh u, substituting (X,P) or
(P,X) in a (b u) removes u in one development, giving Ω I or
Ω (Ω I). Substituting (P,P) gives Ω (Ω u), with only self-loops,
so confluence rules out erasure. This tests the observation alone.
The two mixed results are not equal and give no collision witness.
Run
`python3 -B experiments/route-c/heads.py` to check the relation on
6,835 open bodies through eight nodes and the negative controls.
