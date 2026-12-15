# Route C · Repeated delays · 15 December 2026

[Problem](../research/problem.md) · [Issue 151](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151).
The full count remains open. These are ordinary proofs in λβ.

**Results.** A finite count would bound what can be seen in a linear
number of complete developments, even with an arbitrary open observer.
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
where Ω = (λu.u u)(λu.u u). Here one reads a literal λ-chain followed
by a variable applied to arguments, recursively at any of those arguments,
and stops at an unexposed head redex.

Choose n in the fiber with bₙ > a. By (1) take r with P →* Dʳ Kₙ.
Then C[P] →* C[Dʳ Kₙ] →* Dʳ(C[Kₙ]) for every C, with the **same** r.
By monotonicity and extra developments,
D^(a s)(C[P]) →* D^(s bₙ)(C[Kₙ]) whenever a s + r ≤ s bₙ.
Exposed prefixes survive all reductions. By (3) the endpoint is Bₛ[Kₙ/x].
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
At the outermost copy the input is F^(l(s−1)) x, then F^(l(s−2)) x,
and so on. Join this nest with Bₗₛ **before filling x**. Substitute Kₙ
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
