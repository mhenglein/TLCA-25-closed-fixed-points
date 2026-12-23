# What a horizontal path can never keep supplying

23 December 2026. #150. Base f09719c. Continue the
[exposure strip](idle-spans.md) with a new test imposed by the
machine. The numerical estimates allow arbitrarily sparse head
advances. Can a single ordinary contraction at each return
supply arbitrarily late steps with an argument that has no
abstraction reduct, whatever their positions on the schedule?
First test strong normalization of contracting only such
redexes, including in open terms and under lambdas. The rule
must not require a normal form or prohibit copying a divergent
term. Then test arbitrary widths and identify which part of
the original fixed point count would still need proof.

## An effective budget

For any finite open term write

    h(x)=0,   h(λx.M)=1+h(M),   h(M N)=max(0,h(M)−1).

Beta reduction and substitution can only increase h. The substitution
statement is structural induction. A root contraction now follows from
h((λx.M) N)=h(M) and the contextual cases are monotone. In fact
every term has a reduct with at least h leading binders. For application,
expose the binders of the operator by induction. If at least one is
exposed then supply the argument, retaining the others. The other
cases are immediate. In particular a zero (a term with no abstraction
reduct) has h=0. Variables bound outside the term are read as free.

Allow an ordinary beta contraction anywhere, including in an argument
or under a binder, **only if its operand currently has h=0**. This
includes the proposed zero rule. It has a computable bound. No
condition on uses of the contracted variable is needed. In particular
the operand can be a divergent term and need not be closed.

For an environment v assigning natural numbers to free names and
a list L of natural numbers define W(M,v,L) by structural recursion.
Use fresh names. A list argument records costs of pending operands.

    W(x,v,L)          = v(x)+sum L
    W(λx.M,v,[])      = W(M,v[x↦0],[])+1
    W(λx.M,v,k::L)    = W(M,v[x↦k],L)+1
    W(M N,v,L)        = W(M,v,k::L)+k+1     with k=W(N,v,[]).

For pointwise comparisons on lists of the same length and on
environments, W is monotone, by induction. Also

    h(M) ≤ length(L) ⇒ W(M,v,L++T) = W(M,v,L)+sum T.

Induct on M. The variable takes the sum, a lambda must have an
operand to consume, and at application we add one operand to L.
In particular W(N,v,T)=W(N,v,[])+sum T if h(N)=0. Thus

    W(M[N/x],v,L) = W(M,v[x↦W(N,v,[])],L)       when h(N)=0.

This is induction on M, using the last identity at x. It also
holds for simultaneous substitutions of terms with h=0.

Each allowed step strictly decreases W for **every** v,L. At
the root it costs W(N,v,[])+2 by substitution. In an application
argument the explicit summand k strictly decreases and the use
of k on the stack is monotone. The other positions follow directly
by induction. Hence W(X,0,[]) bounds the number of such steps
in a row from X. The claim is about the length of sequences.
An individual step can certainly expose a new redex, as in
(λx y.y) z z with z free.

**Lean test.** On f09719c with Lean 4.33.1 from formal/, run
lake env lean --stdin with external NeutralCost.lean, SHA-256
44176dd39898f2f999b7cd96ca3b917a4044473f7b11988443b71570e96aa4f2.
The only import is FrontierResearch. NeutralCost.leadPar checks
monotonicity even under parallel reduction. NeutralCost.bound
checks the bound with the final cost retained, for the four rules
root, under lambda, left, right. The axiom reports give propext,
and for bound also Quot.sound. This test does not include the strip.

## A width-one return cannot run even a sparse schedule

Use the [strip](history-orbits.md#reading-the-same-redex-along-a-diagonal).
For one step e in a horizontal path, consider a surviving copy in
its projection. Its argument is a reduct of an instance of e's
argument, up to renaming the ambient variables. This follows step
by step. Work in the argument reduces it, an enclosing substitution
can specialize its free names, work in the body or at a disjoint
site leaves it unchanged, and coincidence leaves no copy. Further
substitutions preserve reduction. Thus the h of the argument can
only increase along a sequence of these projections. Restricting
to the selected slot does not change it.

Suppose each bᵢ uses at most one ordinary contraction. If the
outside path in bⱼ / aⱼ includes a contraction with argument of
h=0 then all b₀,…,bⱼ are nonempty with h=0 on the argument of
each. Indeed follow the surviving copy back successively through
the slot restrictions to b₀. Consequently

    j+1 ≤ W(X,0,[]).

In particular, there are no such payments after this computable
cut, independently of all gaps. One may restart at any later cut
with width one from there onwards. At arbitrary widths the same
bound on total ordinary length applies to a prefix if **each**
step in it has some descendant with h=0, including in any future
outside path. For example, on any infinite horizontal path there
must be infinitely many steps whose every future surviving copy
has argument of positive h, since otherwise the tail has the
displayed finite bound starting at its own first term.

For a concrete schedule take the [inspecting counter](checked-index.md)
with a free θ held fixed (one may enclose the whole term in λθ).
Modify D and B and the initial state as follows, also using the
modified B in L.

    D = λd q n.n B S L n         B = λl n w d.d d θ (s n) N(w) d
    M(n,w) = D D θ n̄ w D.

This inserts just the step (λq n.n B S L n) θ after the first
supply in each block. It has h=0 on its argument. Both the new
terms and the intermediate operator are normal, and the argument
is discarded. Thus the same schedule holds with 9+6n head steps
per block. From block zero at most W(X,0,[]) blocks can be completed
by such a width-one strip. Each outside advance by one bᵢ is at
most one head step, by parallel projection. This also applies
with a rigid wrapper in place of N to obtain the protected slot
in the strip. Nothing here assumes a protected boundary when a
function in the slot is applied to a counter.

## Width two really can alternate payments

Drop inspection but retain a protected slot and a compulsory
h=0 payment on each cycle. With θ free, put

    N(w)=θ w          R=λd u.d d N(u)
    cᵢ=λu.R R (Nⁱ(u))             g(c)=λu.c(N(u))
    V=λv c.c (N(v v (g(c))))     Xᵢ=V V cᵢ.

This is a variant of the [carrier](whole-input.md#exactly-one-comparison-advances-this-counter-without-bound).
Let bᵢ be the two head steps on R R (Nⁱ(u)) under the last
binder. The first takes an operand of h=2 and the second one
of h=0. Let aᵢ supply V twice, contract the application of cᵢ
inside g, then supply the exterior cᵢ. Thus

    Xᵢ →* R R (Nⁱ⁺¹(Xᵢ₊₁)).

The two copies of bᵢ now give the two exterior head steps
and bᵢ₊₁. Indeed the two substitutions for u are N(Xᵢ₊₁)
and N(u), respectively. The former preserves the new slot
once, and the latter gives Nⁱ⁺¹(u) in the body of cᵢ₊₁.
The other residuals are exactly aᵢ₊₁. Thus this is a strip,
with each second payment having the required h=0. Neither
exterior contraction can lose the protected slot.

So merely demanding infinitely many such payments cannot settle
arbitrary widths. This control does not inspect a changing
numeral. The problem of an unrestricted strip for the inspecting
clock is open, as are the changes of comparison and the count.
