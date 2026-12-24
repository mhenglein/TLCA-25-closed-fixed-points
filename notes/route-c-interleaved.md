# Two steps are necessary and sufficient for the projected input test

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7922994926) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/interleaved.py)

**Every attainable count occurs with the following obstruction.** There
are closed F,G,P with P G = F P by composition, bijective on fixed
classes. At no n ≥ 0 is there a closed U with both equations

    P(U(G u,a)) = F a,              U(Gⁿ z,P(Gⁿ z)) = Gⁿ⁺¹ z.            (1)

Here u,a,z are free. Replacing G u by G² u in the first test
makes both equations possible for every n ≥ 2 with a single program.
Thus the [one-step argument](route-c-no-reset.md#resetting-just-the-next-step)
can really fail. Yet the two open axes transfer in **both** directions
with an exponent increase of two. This rules out one proposed use of
the failure. The construction also has no open section through a fixed
point. We give its precise substitute below. This is an ordinary proof
in finite pure λβ, with the full count still open.

## Two alternating fields

Use I = λx.x, K = λx y.x and Ω = (λx.x x)(λx.x x). Put
⟨x,u,v⟩ = λh.h x u v, with selectors H,D,L for the three coordinates.
For an arbitrary starting operator f put

    F y = ⟨f(y H), Ω I (y L), J(y D)⟩.

Use the [normal list J](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56ec95db37fbfd75c2ae6c6121c39bb7d86897b2/notes/finite-without-return.md#2-normal-generators)
to make v ↦ J(Ω I v) have just one fixed class W. Print Ω I v
opposite Ω I w for every pair of certified fixed values v,w of this
map. Use I,I on failed proof trials. As in the
[earlier construction](route-c-no-reset.md#an-example-preserving-the-count),
a proposed numerical index determines the literal classifier text
before any proofs are checked. Take an index fixed point of the
bounded proof checker with this output rule. Every pair of fixed
values agrees by the printed link and the two equations. Existence
is ordinary self-application. Hence F-fixed points are exactly
⟨x,Ω I W,W⟩ for f-fixed x. Only closed prints are used.

## The projection

Set A = λh.h K, b = λu.K, T p = λh.h (p b) and P t = t A.
Then T A = A and T(T p) = A openly. Use the abbreviations

    Z(y,c) = ⟨f(y H), Ω I c, J(y D)⟩,
    S(p,y,c) = p (λr.r Z(y,c) (Ω r c)),
    G t = λp.S(p,P t,t (T p) L).

The equations below follow by substitution. In particular P(G t) = F(P t).
With y = P t,

    (G t)(T p) = (p b) (F y) (Ω (p b) (y L)),
    C(p,y) = (p b) (F y) (Ω (p b) (y L)) L,
    E y = λp.S(p,F y,C(p,y)),
    G² t = E(P t),         P(E y) = F² y,        G(E y) = E(F y).

For the last two equations use the first factorization at t = λu.y
and project or apply G. Thus P,E are inverse on fixed classes and
also preserve every least period, with the two-step shift on returning
to a periodic input. For example, on a cycle of length d compose E
with F raised to any nonnegative exponent congruent to −2 modulo d
to invert P.

If M(z,X) = Fᵈ z = M(X,z) openly at a fixed X then

    N(u,v) = E(M(P u,P v))

gives the axes for G at E X with exponent d+2. Interchange E and P
for the converse. This calculation needs only the two compositions
and intertwining. In particular it works for every normal-tag
collision in the [single-centre test](route-c-projected-trace.md#transport-a-collision-down-a-chain).

There is no R with P(R a) = a openly and R X = E X at even one
fixed X. Indeed R a p must have weak head p with one operand Y(a,p).
A bare a would not give the p head at X, and a with arguments fails
at p = A. Divergence and binders persist. Now Y(a,A) K = a while
Y(X,p) K = Z(X,C(p,X)). Thus Y(a,p) K cannot expose p since its
specialization at X gives a binder. It must expose bare a. But
Z(X,C(p,X)) differs from X in its second field since C(p,X) has
free head p. This explains the need for a delayed section.

## A value that cannot be read

If (1) holds at any n it holds at all larger n by substitution.
Take n ≥ 2. Set y₀ = ⟨I,w,I⟩ for even n and ⟨I,I,w⟩ for odd n,
using fresh w. Write yᵢ = Fⁱ y₀, vᵢ = yᵢ L and z = λh.y₀. Put

    t = Gⁿ z = E yₙ₋₂,         a₀ = P t = yₙ,       v = vₙ₋₁.

We claim no closed program on t,a₀ and a fresh p gives

    Ω (p b) v.                                                       (2)

Use the displayed representatives, contracting tuple selections.
Here v₀,v₁ are the chosen third entry and J of the second, and
vᵢ₊₂ = J(Ω I vᵢ). Thus vₙ₋₂ is w-free. In v the one w is below
m = ⌊(n−1)/2⌋ applications Ω I to a payload. In yₙ its only source
is the second entry Ω I v. In t its sources occur in

    λs.s (λr.r ⟨f(yₙ₋₁ H), Ω I c, J(yₙ₋₁ D)⟩ (Ω r c)),
    c = (s b) yₙ₋₁ (Ω (s b) vₙ₋₂) L.

In c only the last coordinate of yₙ₋₁ contains w. In particular
every w lies inside the last operand of **m+1 nested marked**
applications Ω R Q. Each outermost mark has R = I or R = r
in the immediate context (r Z) (Ω r c).

Call a spelling protected if every w has such a chain and its
outermost mark satisfies the following condition. Its receiver has
a binder reduct, or its immediate parent has form

    (R′ Z) (Ω R Q),       R′ = R modulo β.

A marked application cannot contract across either of its last two
operands, since Ω only steps to itself. Substitution copies or erases
the entire marked subtree and preserves the chain for each surviving
w. Until the operator application R′ Z contracts, R′ and R remain
convertible by congruence and capture-free substitution. To contract
it R′ must supply a binder, giving the first alternative permanently
by confluence. An enclosing
contraction preserves this argument even when it copies the whole
context under another binder. A copy inserted inside another mark
keeps its own witnesses.

Thus protection is preserved by reduction and by substituting
protected terms for names other than w. In particular any program
as above has a protected spelling. No protected spelling can equal
(2). Otherwise join and continue on the target side to
[finished forests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56ec95db37fbfd75c2ae6c6121c39bb7d86897b2/notes/finite-without-return.md#cofinal-finite-forests)
successively at the nested J fields on the old payload path. Each
old payload persists once, and new prints have no w. Hence w survives
once. Exactly m+1 subterms Ω R Q have w in Q on this path. Between
them one passes through generator spines, child applications or the
local receiver wrapper, none headed by literal Ω. So the outermost
of the m+1 marks must be at the root. There is no parent and p b
cannot reach a binder. This proves the claim.

## Keeping the previous input free

Use a fresh u. Write u₀ = Gⁿ⁻¹ z, so G u₀ = t. Before filling u
we use a syntactic condition on its occurrences. Allow

    u A H,        u A D,        Ω R (u (λh.h s) L)

with h fresh for s. In the third case require that R has a binder
reduct or that the immediate parent is (R′ Z′) (Ω R (u (λh.h s) L))
where

    R′ = R,              Z′ = ⟨U₁,U₂,J(u A D)⟩                       (3)

modulo β for local terms U₁,U₂. Require the condition recursively
on u occurrences in R and s. Call such a spelling admissible.
Use a covering by the displayed pieces, without counting pieces
again inside their own required skeleton.

G u is admissible by its formula with s = p b. Admissibility is
preserved by β reduction. The two neutral applications are rigid.
In the last piece only R,s can change, apart from the Ω loop.
The same immediate-parent argument as above handles (3). In
particular J(u A D) has no local free names. Substitution copies or
erases whole pieces, with the same rule recursively inside R,s.
This is also why one can apply closed programs to G u and fresh
variables other than u without violating the condition.

On filling u₀, an admissible spelling has a protected representative.
Indeed u₀ A H and u₀ A D are w-free up to β. Also

    u₀ (λh.h s) L = s yₙ₋₁ (Ω s vₙ₋₂) L

by the definition of G, since T (λh.h s) = A. Thus the surrounding
Ω R supplies exactly the needed extra mark above v inside yₙ₋₁.
Work from the innermost pieces outward, keeping existing witnesses
in R,s. The condition on the immediate parent still holds by
conversion. This conclusion allows other free names to be filled
by protected representatives too.

## Extracting the operand

Assume (1) and set a = ⟨i,j,x⟩ at fresh variables. Write σ for the
simultaneous filling

    u := u₀,       i := a₀ H,       j := a₀ D,       x := vₙ.

It gives a = a₀. All fillings other than u have protected spellings.
With p fresh, U(G u,a) p exposes p with one operand Y. Setting
p = A gives a binder, excluding the other free heads. Applying σ
gives exactly one argument at p. Put V = Y K D. We have

    V[p:=A] = Ω I x,        Vσ = Ω I (C(p,yₙ₋₁)).

The open weak-head run of V is infinite. Neither substitution
terminates and no free head is filled by both. Its first
[permanent push](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56ec95db37fbfd75c2ae6c6121c39bb7d86897b2/notes/divergent-cost.md#1-the-machine-and-its-observations)
therefore gives an open operand Q with

    Q[p:=A] = x,            Qσ = (p b) yₙ (Ω (p b) v) L.               (4)

For precision run the ordinary head machine with literal substitution.
A state is a term and a stack of terms. Push an operand, or pop and
substitute at a binder. Each transition before a free dispatch
commutes with filling by the substitution lemma, using fresh binders.
A free dispatch or empty-stack binder would stop at least one of
the two runs, so both infinite runs are fillings of this one run,
including the exact stack at each visit. Take a join on either side
with the displayed Ω application. By [exact head factorization](../research/claims/C019.md#evidence-for-the-reduction-order)
a head prefix exposes a bottom operand reducing to the final one,
with operator reducing to Ω I. That operator cannot reach a binder
by confluence, so this push never pops. There is only one permanent
bottom push. It occurs at the same visit in both runs. Take Q to
be its literal open operand. This argument allows arbitrary copying
and erasure before the visit.

We check the two cuts in the syntax. In the head reduct p Y,
taking Y preserves admissibility. No piece straddles the cut
and p alone is not the application R′ Z′ in (3). Thus V is
admissible. At the permanent push the assembled term O Q is a
reduct of V. O Q cannot be a neutral piece since the run diverges.
If it were the Ω piece, Q[p:=A] would retain head u instead of x.
Q cannot itself be an Ω piece either by (4). Thus Q is admissible.

The first equation of (4) excludes every head except p or bare x.
The latter fails the other equation. Hence Q reduces to

    p B₁ B₂ B₃ B₄.

Under σ these operands equal b, yₙ, Ω (p b) v and L respectively
by confluence at the free head. If B₃ is admissible this gives a
protected representative of (2), already excluded. The only possible
loss of a witness here is a whole Ω piece at the root of B₃ with
its required parent outside. The enclosing spine has head p so
cannot be inside a piece. By (3) we then have

    B₂ = ⟨U₁,U₂,J(u A D)⟩.

Replace just B₂ by ⟨U₁,U₂,y⟩ for fresh y, put p = A and apply all
of σ except the filling for x. Call this term N(x,y), keeping w free.
Since J(u₀ A D) = vₙ, restoring y gives N(x,vₙ) = x by (4).
Restoring x instead gives N(vₙ,y) = y, since A b = K and the last
operand becomes L. This is impossible. The weak head must be x or y,
and the axis leaving that name free forces zero arguments. That bare
name fails the other axis. This completes the negative proof.

## Why restricting the first test changes the result

An attempted strengthening failed. For t = E y, use

    S₀ = λx k.p b a (Ω (p b) (x L)),
    d = λh.h (λx k i j.x D) S₀ I,
    U₀(t,a) = λp.p (λr.r ⟨f(a H), t d, J(a D)⟩ (Ω r (t (T p) L))).

Here p in S₀ and d is bound in U₀. We have d b = S₀ and
d (λr.r Z′ Q′) = Z′ D when Z′ is independent of r. Hence

    t d = Ω I (C(d,y))
        = Ω I ((p b) a (Ω (p b) (F y L)) L).

At p = A this is Ω I (a L), so P(U₀(t,a)) = F a. At a = P t = F² y
it equals Ω I (t (T p) L). Thus U₀(t,P t) = G t. This handles every
t in the image of G² simultaneously, since E y = G² (λu.y).
At t = G u the field is instead Ω I (u (T d) L), with u free. The shortcut builds a
whole Ω application by using the supplied t. It does not expose
its last operand. This is precisely where a proof taking a subterm
after filling t would fail.

The controls compare the open identities and this shortcut in two
reducers with a normal stand-in for J. They try 320 extractions over
eight depths and check 720 finite actions. The uniform negative result
uses the proof above. The open question is how to break the axes when
even a delayed transfer is unavailable.
