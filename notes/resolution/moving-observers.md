# Can tests at changing levels protect one chosen fixed point?

23 December 2026. #150. Base 3c32337. Work over all finite untyped
terms modulo beta. The aim is to use the increasing prices from
[Fixed endpoint](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-endpoint.md)
even when one closed fixed point must keep using the protected action.
Consider changing the observer itself on every use, for example by
testing a solution on distinct numerals. Allow a new representation of
the result at every level. Could the costs of these changes of spelling
pay for actions faster than every constant rate? If so, charge each
candidate proof its own eventual rate. The desired conclusion would be
separation in a construction that also covers every solution. Test
whether a chain of comparison inequalities already prevents this,
first for inlined actions with arbitrary observers, then for a family of
late tests at a parameter. Test the sum across levels in temporary Lean.
A restriction on one pricing argument cannot settle the fixed count.

## A bound for the whole chain

Use the directed price d(U,V), the least number of parallel beta
rounds on U to a common reduct with V, at no charge on V. It is
infinite when there is no such reduct. A round contracts a subset
of the pre-existing redexes from inside out, with idling. Use the
[rectangle](../../formal/FrontierResearch/Directed/Budget.lean) for
the triangle inequality. Placing the comparison inside any one
template, including copying and binding, never raises the price.

Let F be a fixed unary template, P = F(P) modulo beta, and K_i, J_i
arbitrary unary templates for i ≥ 0. They need not be iterations of
any operation. Write A_i for chosen spellings of K_i(P). All of
these may be closed. The argument also works with extra free names.
Assume a saving s_i ≥ 0 on the named action, in the precise sense

    d(A_i,J_i(y)) ≥ s_i + d(A_(i+1),y).                                 (1)

Only y = K_(i+1)(F^j(P)) will be needed. Charge the observer change

    b(i,j) = d(K_i(F^(j+1)(P)), J_i(K_(i+1)(F^j(P)))).

For every start r and length n, including zero,

    ∑_{i=r}^{r+n−1} (s_i − b(i,r+n−1−i)) + d(A_(r+n),K_(r+n)(P))
        ≤ d(A_r,K_r(P)) + d(P,F^n(P)).                                  (2)

Use the formulation with all b's added to the right if any is
infinite. Indeed start by comparing A_r with K_r(F^n(P)) using the
two costs on the right. At the current i append the comparison
priced b(i,r+n−1−i), then use (1). The next comparison contains
one fewer copy of F. Iterate. Only the initial spelling change has
been charged, even if the remaining changes have no uniform bound
and even if later observers have enormously many occurrences of
their arguments. For the other direction of (2) in the sense of
pricing the opposite arm, reverse **all** the comparisons, including
the assumed transfer (1), and use the same proof.

In particular if K_i(F(x)) = J_i(K_(i+1)(x)) openly with cost at
most b_i, the limsup of the averages of s_i − b_i from any fixed
start is at most the forward rate of P. This follows by substitution
and subadditivity of d(P,F^n(P)) in n. It suffices that the same
bound holds at the actual spellings in (2). A version with u incoming
coordinates uses their maximum price at the start. If (1) only
supplies a choice among several successor comparisons, one must
follow the supplied choice, rather than charge every successor.

There is a direct implication for an exceptional parameter c. Suppose
P is fixed at c=K, where the beta class of K is undecidable. If at
each prescribed i,j the displayed square on the powers of P at
parameter c commutes for every c unequal to K, it commutes also at
K. Otherwise searching for the square in parallel with searching for
c = K decides this class. This statement allows the templates to be
computably supplied from c, provided success is beta invariant.
If the price **at K** must grow by (2), a mere search for all these
squares at the other parameters cannot rule that out. The
undecidability argument concerns existence of a comparison, not
a bound on its price. In particular there is no inference that
a price for one spelling works at another.

## Can all the proposed savings occur?

Yes, even with an injective observer at every level and no loss of
the original argument at any finite cut. This also tests the sign
and the magnitude of the correction in (2).

Use literal Scott numerals with 0 = λb c.b, s(t) = λb c.c t and
ī = s^i(0). Adapt the [pulse computation](checked-index.md) by
inserting one unused binder between visits. Use fresh binders,
left association and these literal templates.

    S = λt p.p p t                 B = λl m x d a.d d x (s m)
    L = λr t.t B S r               D = λd x n.n B S L n x d
    K_i(x) = D D x ī              J_i(y) = λa.y.

Writing C(t,m,x) = t B S L m x D, we obtain

    K_i(x) →³ C(ī,ī,x)
    C(s t,m,x) →² S t L m x D →² L L t m x D →² C(t,m,x)
    C(0,m,x) →² B L m x D →⁴ λa.D D x (s m).

Consequently K_i(x) →^(9+6i) J_i(K_(i+1)(x)). Before the first
binder is exposed the only alternative to the next indicated redex
is work inside x. Indeed before the last supply to B the body is
headed by its bound d. All partially supplied copies of D, of
the numerals, of S and of L retain a bound head or a lone variable.
The numerals and the four programs are normal. In particular a
parallel round can take at most one indicated step and the final
such step cannot also open the next D D.

Every K_i is injective on the entire beta quotient. In a common
reduct remove all the leading binders, say k. On each side precisely
k whole visits have finished. The body is a stop of the next visit
with a reduct of that side's argument. Advance it on the left to
the literal start D D x' with the next numeral as final argument,
under any additional binder used to finish the visit. Specifically
if already at a start, leave it there. Otherwise complete through
the very next binder and stop. On the right this resulting body
must also be at a start. Its head is D with three operands. The
only other three-operand stop occurs after B takes L, with four
initial binders in its head instead of three. Other stops have
one, two or at least four operands. These counts do not inspect x.
In a partially supplied B the d head persists even under reductions
of x. Thus the original arguments have a common reduct at the
middle operand. Conversely equality of arguments suffices.

Take F to be the identity template, P the identity combinator and
A_i the literal K_i(P). For every y we have equality in (1) with
s_i = 9+6i. To meet a binder the first arm must finish the whole
visit, since P is normal. After that the common vacuous binder
strips away with exactly the remaining budget. Conversely prepend
the visit to any continuation join. Thus the squares hold openly,
every b(i,j) is exactly s_i and d(P,F^n(P)) vanishes. Large prices
can therefore occur at **every** level of an injective presentation
of the identity.

## Checks and stopping point

In formal/ on Lean 4.33.1 use lake env lean --stdin with the following
two external tests. Each dependency report listed propext and Quot.sound.

* Observations.lean, SHA-256
  2603b55bb0fc20c8d1ed5f04ac79883f4a17ad18239d3fd2dd95dfb6be2456b1.
  Observation.amount checks the actual directed comparison and sum
  for arbitrary changing K_i, J_i assuming nonexpansion for K_i,
  the squares on the indicated spellings and the one-step transfer.
* Transitions.lean, SHA-256
  a1c6f10cdb1e8d7cb38a89d3580844e6eab8df8516c0f20535b4d41004e065ea.
  Boundary.beyond checks that a line of forced application steps
  leading to a lambda leaves the claimed remaining budget inside it.
  The hypotheses require that every parallel step before the binder
  either idles or takes the displayed next step.

An early Lean induction needed the endpoint generalized. The exact
program trace, injectivity, and the argument with undecidable K are
ordinary proofs. No assumption of the transfer at an escape through
a different instruction has been proved. Freeze attempts based just
on changing the presentations of successive actions. The remaining
possibility would need a reason to compare the price on a chosen
orbit with prices on other orbits, or a method independent of rates.
