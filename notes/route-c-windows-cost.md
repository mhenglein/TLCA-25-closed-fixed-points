# Long stretches of cheap comparisons force infinitely many solutions

21 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7911282134) · [Problem](../research/problem.md) · [Checks](../experiments/route-c/window_cost.py)

**Ordinary theorem in λβ.** For the state-dependent lists below it
suffices to bound the **average** cost along arbitrarily long finite
windows. Starts, menus and costs may change with the window. We
only need a bound over those windows. The conclusion recovers
every closed action backwards modulo eventual meeting. In particular
one closed program injects all closed β-classes into fixed points.
For lists linking all values at designated states we obtain an exact
one-or-infinite classification by a single open test.

In the example, at each closed z the map X ↦ (Fⁿ X) z becomes
constant at a finite, unbounded and noncomputable threshold. Before
then it is injective on the same closed family at every z. Thus
**all periodic answers agree on every closed argument**.
At each step a listed alternative actually equals the next answer.
Nonetheless the answer functions carry arbitrary dynamics. We get
unbounded directed costs at closed arguments in both directions
between any two of the separated probes. This uses the finite windows
themselves, with no passage to equality at an infinite limit state.
The unrestricted count in Q001 stays open.

## A window test

Use the [stream list of Open clocks §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/open-clocks.md#1-advancing-the-counter)
with literal triples, projections K₀,K₁,K₂, and Jᵣ(x) its inlined
abstraction. A print of r means r K₂ … K₂ Kᵢ with any finite number of
K₂ arguments and i = 0 or 1. Write ⟨u,v⟩ = λk.k u v. Fix arbitrary
templates r(z), s(z) with only z possibly free. Put

    B(z,x) = ⟨z,J_{r(z)}(x)⟩,       F X = λz.B(z,X s(z)).

Always freshen binders. Let d(U,V) count the least parallel β rounds
on U to a common reduct with V, allowing arbitrary work on V. It
satisfies the triangle inequality and advancing U is free, by the
parallel diamond. We use the following reading.

    d(B(z,x), B(w,y)) ≤ p   ⇒   d(x,v) ≤ p
       for v literally y or a print of r(w).                          (1)

Cancel the pair at the join and use reading 2 in the link. Namely,
extend the joined list to p cofinal waves on the left. The old
wrapper persists, with just p developments in its payload. The right
side there supplies the old payload or a reduct of a literal print.
No conversion of a raw program into its value is charged on the left.

For arbitrarily large n choose a start z₀ and put zᵢ₊₁ = s(zᵢ).
Allow open starts, keeping their names free. For 1 ≤ i ≤ n take sets
Mᵢ of terms containing every literal print of r(zᵢ₋₁) **whose class
is of the form B(zᵢ,v)** for some v. No decision procedure for the
sets is assumed. Require for 1 ≤ i < n that

    for each y in Mᵢ there exists w in Mᵢ₊₁
    with d(y,B(zᵢ,w)) ≤ bᵢ,              ∑ bᵢ ≤ C n.                 (2)

The constant C is uniform. Costs are nonnegative. Empty menus are
permitted. At a listed exit one can thus pay for a new presentation
of that term. At the next step every eligible alternative is again
allowed, even if the previous payment was made for a different one.

## Probes and quantitative conclusion

For any closed T we construct closed E with

    E t = F(E(T t)),        E t = E u  iff  ∃j ≥ 0, Tʲ t = Tʲ u       (3)

for all closed t,u. Write = for β. Use I = λx.x. The code of a closed
term is λi followed by the term with every application m n recursively
written i m′ n′. Such a code is normal and decodes on I. Let P,Q,L
code λz x.B(z,x), λz.s(z), T respectively. With g copies of I in
each indicated position put

    H = λi₁ … i_g d p q l z t k.
           p I z (d I … I d p q l (q I z) (l I t)) k
    X(z,t) = H I … I H P Q L z t,          E = λt z.X(z,t).

H is normal. After the g delays and the six supplies through t
the first binder is λk with the displayed body instantiated.
It reaches B(z,X(s(z),T t)) in at most c parallel rounds, with c
independent of g,z,t. Decode just the three fixed codes and supply
the two arguments to the first, the state to the second, and the
fresh k to the resulting literal pair. The long recursive spine
is left intact. This proves the first law of (3) and hence the
reverse implication in the second law. No η is used.

Suppose the two tags never meet. At any given window start let
p = d(X(z₀,t), X(z₀,u)), assuming this is finite. We claim

    p ≥ ng − nc − ∑ bᵢ.                                                (4)

Keep a comparison from X(z′,t′) with z′ = zᵢ and t′ = Tⁱ t modulo β.
The target at step i is either the literal X(zᵢ,Tⁱ u) or an element
of Mᵢ. Initially it is the first. For that target, an application
join would identify the two tags. Indeed by [exact weak head
factorization](../research/claims/C019.md) the last argument stays pending until the first
binder appears, and the inner suffix at any earlier stop keeps that
last application. At a binder join the right term has therefore
reduced through its first binder. Append the decoding at cost c
by projecting over this join to obtain the target B(zᵢ,X(zᵢ₊₁,Tⁱ⁺¹ u)).
For a menu target append (2) instead. These are the only charges.

Against a literal pair the left has to spend at least g rounds.
Until the g guards are gone only one spine redex can fire per
round and all internal work is in z′ or t′. Cut just after those
rounds and advance freely by the prescribed heads and decoding
with the resulting operands. This is the [delay argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/stopping-printers.md#1-delaying-a-tagged-solution).
Apply (1). The next left term has the required form with both
labels updated. Every raw alternative met represents a B(zᵢ₊₁,v),
since the next left term has that form modulo β. The right old
choice is the next probe or the w paid for in (2). Thus we spend
at least g at every step and the final bound is nonnegative.
There is no need to compare a menu entry beyond the window.
This proves (4).

Take g > c+C. Equality of E t and E u would give a **uniform**
finite p at all starts. Apply their join to a fresh argument,
take the two heads of E on both sides by the rectangle and then
substitute any start. This contradicts (4). In particular T = I
gives the claimed injection. A single T can run every closed
program on its own data by T⟨A,x⟩ = ⟨A,A x⟩. Cyclic permutations
of any finite length with an arbitrary unchanged closed label
thus give disjoint cycles of that exact length for F, in reverse.

## Exact dichotomy for lists targeting states

Take any s as above and a computable sequence of templates aⱼ(z).
Construct a stream L*(z) of triples whose successive first two
entries enumerate the pairs

    ⟨aⱼ(z),U(aⱼ(z))⟩   and   ⟨aⱼ(z),I⟩

for all j and all closed unary programs U, with no totality condition.
A head recursion on a numeral can emit each triple with the next
call in its third slot, using the normal code interpreter on closed
texts, including the abstractions λz.aⱼ(z) applied back to z.
Only β values are required there. Write [a,b,c] for a triple.

    V = λd z.⟨z,J_{[d d s(z), d d s(z), L*(z)]}(d d s(z))⟩
    D(z) = V V z,          r(z) = [D(s(z)), D(s(z)), L*(z)].

Use this r and s in F. The two heads of D give B(z,D(s(z))).
Thus λz.D(z) is fixed. For any term z put

    q(z) = min { i ≥ 1 | sⁱ(z) = aⱼ(sⁱ⁻¹(z)) for some j }.

Use ∞ for an empty set. For **every** closed X,

    n > q(z)    ⇒    (Fⁿ X) z = D(z).

Indeed at depth q(z) both remaining values are pairs with that
same state, since at least one F application remains. Each second
component is a closed unary program applied to that state. Indeed
for F Y take λu.J_{r(u)}(Y s(u)) with Y closed. The stream
at the preceding level links each to the pair with second field I
by the front/back identity of J. Apply the equations backwards
the remaining finite number of times. This covers the intersection
of all images of powers, without requiring coherent predecessors.
In particular when q(s(z)) is finite, both first alternatives
match the next value of every periodic answer.

**Sharpness.** For 0 ≤ n ≤ q(z) take Xₜ = λu.Ω t with Ω the usual
self-loop. Then t ↦ (Fⁿ Xₜ) z is injective modulo β. At n = 0
cancel Ω. For positive n, from outside in, cancel each pair and
read the two J inputs at a join. If their old wrappers differ, each
input equals some print by the two-sided finished reading of (1).
Until the last layer the inputs are pairs at state sⁱ(z) with
i < q(z). Both could only match D(sⁱ(z)), so they agree anyway.
At the last layer neither Ω t can match a print since every print
is a pair. This recovers equality down to Ω t and hence to t.

If q(z₀) > n, every tail print in the first n rows is ineligible
by its first field. The first two literal prints r(zᵢ₋₁) K₀ and
r(zᵢ₋₁) K₁ reach D(zᵢ) in four head steps. Use them and D(zᵢ)
as the menu and pay at most six using the two heads of D.

Now test q on **one fresh variable**. A finite result makes a power
constant on closed inputs. Indeed abstract that variable in the
equality above, using that positive iterates and the default have
binder representatives. Thus there is exactly one periodic class.
An infinite result gives (2) with C = 6 at every length and hence
(3), including countably infinitely many fixed classes. This
settles the count for the whole family. It uses the fact that a
match at one state links *every* unary program there. Selective
lists need not do that.

## A live alternative at every closed state

Let s(z) = ⟨I,z⟩. Effectively enumerate all closed texts eⱼ with
e₀ = I. Take aⱼ(z) = s^{m(j)}(eⱼ) where m(j) = 2ʲ. At every
closed z the threshold is finite by taking eⱼ literally z. At a
fresh variable the threshold is infinite by pair cancellation.
Thus the dichotomy gives (3) while all infinitely backward answers
agree at all closed arguments.

Even testing q(z) = 1 is undecidable. By pair cancellation this
says z = I or z = s^{m(j)−1}(eⱼ) for some j ≥ 1. Take a head
simulation returning I on halting and having no abstraction reduct
otherwise. This is a reduction of the halting problem, since all
the other targets also reach binders. There is still a computable
upper bound from a given text by finding its enumeration index.

There are arbitrarily long windows even with **closed** starts.
Choose among the infinitely many distinct closed normal forms
λa₁ … aₖ.a₁ with k ≥ 2. None is a pair. A match at i ≤ n is
impossible if m(j)>i by pair cancellation. Otherwise only finitely
many j and i matter and each rules out at most one base.
This choice need not be effective. Every closed start eventually
has a tail hit, so these stretches cannot simply continue forever.
Both directions of (4) apply even though all the closed probe
evaluations agree. Every E t belongs to the image of every power by
(3), with no periodicity required.

Run `python3.12 -B experiments/route-c/window_cost.py`. The two
reducers check the literal link, the D equation and probe openings
with a finite tail. The arithmetic controls allow a new price choice
at each step. The finite threshold checks simulate the stated pair
identifications. They do not prove the unbounded theorem. The remaining
global question is whether every putative finite list example with
more than one class can be given windows satisfying (2), possibly
after changing its presentation.
