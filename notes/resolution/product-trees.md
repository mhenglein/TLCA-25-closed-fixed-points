# What an absorber hides, and how to split several fields

24 December 2026. #150. Draft base 67b163d. Pure beta on finite
untyped terms. This follows up the Opus 5.5 fourth product review,
in particular its counterexample for a commuting pair, its tree
argument for commutativity and its one-hole reduction. We give
the argument with just an absorber, address infinite trees and
prove the proposed comparison at **any finite number of holes**.
We also give a separate route to the distance conclusion in
[Shifting a list](shift-products.md).

## Question and test

Can one drop the no-abstraction condition in
[Product paths §§1-2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/product-paths.md#2-what-happens-to-paths)?
First try composition, with only the tested pair commuting.
Then test arbitrary commutative or absorbing presentations for
a visible input. Try to move the comparison to all fields of a
finite tree, allowing arbitrary multiplication and a middle
point outside the monoid. The remaining cases are a tree with
functional fields and an infinite tree. For a solution to
[Q001](../../research/questions/Q001.md) by this route one
would still need an actual retract with exactly the specified
idempotents, or a method applying to arbitrary operators.

Use a closed retraction ρ onto a monoid M, with a closed product,
identity e and p(x,y) the product of ρx and ρy. A zero **term**
has no abstraction reduct. A multiplicative absorber 0 is an
element of M satisfying 0x=x0=0. The conditions are different.
Use T for any reflexive symmetric relation on closed beta
classes compatible with application, hence with every closed
program on arbitrarily many inputs. For commuting u,v in M
the desired inference is

    u T w T v     implies    u²v T uv².                                 (1)

## 1. Commuting at two arguments is insufficient

Let ρx = λb.x b and p(x,y) = λb.x(y b). This gives composition
on the image of ρ with e = I. These are beta laws, by direct
reduction at the retained binder. Every member is an abstraction
up to beta. Put B = λv b.b v. Then I and B commute but B and
its composite with itself are distinct normal forms.

Take Ω = (λx.x x)(λx.x x), and use the smallest T containing
every pair (a,Ω). Equivalently take a single program applied to
two lists of equal length with each coordinate equal or having
an Ω endpoint. Combine input lists to check compatibility.
No two different normal forms are T-related. To see it, fix all
equal coordinates, and group the others according to which
side has Ω. Use one fresh name for each position. On reduction
to the left normal form, omit the steps inside Ω on the left,
which just stutter. Those Ω positions must disappear. Thus
the same normal form is obtained by filling **both** groups of
positions with their non-Ω endpoints. The other reduction
gives the other normal form there. Use confluence.

Consequently I T Ω T B, but (1) would relate B to its square.
Also the shortest path distances from I to B and B to its
square are both two. This metric has discrete steps. The
counterexample to (1) does not by itself refute a theorem
requiring arbitrarily fine subdivision. The monoid is
noncommutative, has no absorber and has infinitely many
idempotents (including all constant functions). It does not
answer (1) in the two-idempotent problem.

## 2. First visible input

For the Berarducci tree use the root decomposition and weak
head factorization in [Hidden demand §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/hidden-demand.md).
Display a variable, binder or application whose operator has
no abstraction reduct, if possible, otherwise bottom. Recurse
on the children. A displayed node persists. For a root-active
term (bottom here), weak head evaluation must contract at the
root infinitely often. Otherwise a final operator cannot reach
a binder, or a weak head form has been reached. The infinite
root contractions replay under substitution, which therefore
preserves root activity. Also an infinite weak head reduction
stays infinite under substitution.

**Fact.** In each of the following situations p(x,y) has neither
input in its Berarducci tree, with x,y distinct fresh names.

* M is commutative.
* M has an absorber. In fact it suffices to have a constant row
  and a constant column, with constancy on closed arguments.
* Some element has no abstraction reduct.

It follows that all products and all members of M have the same
Berarducci tree. Also ρ at a free input has no visible occurrence
of that input in this tree.

For the first two cases, consider the shallowest root of a
**maximal spine** headed by an input, say x with k arguments.
Its path persists under closed substitutions. In fact binders
persist and for each ancestor application one can follow its
operator spine. It either ends in a bound head, is stopped by
a term with infinite weak head evaluation, or would already
give a shallower input spine. This includes infinite left
branches. At the selected position, using the two constants
λa₁…aₖ.I and λa₁…aₖ.K as x gives different trees whatever
y is (K = λu v.u). For commutativity swap those inputs. For
constancy fix y in the constant column. A y-headed spine uses
the constant row. Neither situation permits the difference.
With no visible input the same persistence argument at all
finite paths gives independence, including at bottom. Since
ρu = p(u,e) on closed inputs the same two constants test ρ.

In the last case p(x,y) cannot reach an abstraction by the unit
laws. If M has one member the constant-row argument applies.
Otherwise a weak head form would be x or y with k arguments.
Associating the triple Ω,Ω,Ω gives Ω with 2k arguments versus
Ω with k, impossible unless k=0, when a projection contradicts
the unit laws. Hence every instance of p, and so every ρu, has
no weak head normal form. Now a first input spine in the tree
of ρx would distinguish ρu and ρ(ρu), taking u = λa₁…aₖ.I
at that position. For p, put e in the other coordinate and
use ρ. This proves the fact.

The absorber case applies to **every** finite idempotent set,
by [Uniform calls §3](uniform-calls.md#3-application-to-an-entire-retract).
Agreement of trees alone must not be interpreted as a finite
list of root-active subterms accounting for every difference.
For example two distinct fixed points of λx b.b x may have
the same *infinite* tree without any bottom in it. The
[component construction](rigid-carrier.md) supplies such pairs.

## 3. Restriction to closed fields

Suppose there are finitely many idempotents, at least two.
Suppose one idempotent f has a finite Lévy–Longo tree and
in some display of the tree each bottom position is occupied
by a **closed** zero term. There must be at least one such
position, since a finite total tree gives a normal form and
the common tree would force a singleton.

Write J(a) for the visible finite template with bare terms
a₁,…,a_h inserted at its h holes. The tree is made of binders
and variable heads with their operand lists. No hole is the
operator of a visible application. Thus J is injective on
closed tuples by comparing reducts at the holes. There are
closed extractions π_j with π_j(J(a)) = a_j. For instance
give all binders on the path the same program

    λu₁…u_N k.k u₁ … u_N

where N bounds all visible arities. At a head with d arguments
supply N−d dummies and the selector for the desired child.
Stop at the hole, whose filling is closed. This also handles a
root hole by the identity program.

Write M₀ = M ∩ im J. Then

* M₀ is a submonoid containing all idempotents and **all**
  2ⁿ-th powers for one n ≥ 1.
* On closed tuples there are programs C,Q giving

      p(J(a),J(b)) = J(C(a,b)),        ρ(J(a)) = J(Q(a)).               (2)

  C is associative on all closed tuples. Q retracts onto the
  tuples for M₀ and each component of C and Q has no abstraction
  reduct even at free inputs.

Here we use the conditional reduction already proved in
[Erasing arguments §§1,6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md).
Explicitly, take the square F = λx.p(x,x). At f the hit F f = f
gives the open equation F(J(a)) = J(G(a)) by marking the closed
zero fillers at a join. Use no retained names at any hole.
The alternative to a uniform displayed iterate Fⁿ z = J(A(z))
at a free z is an injection into the fixed points. This is
excluded by finiteness. Increase n if necessary. This puts all
2ⁿ-th powers in im J and includes the idempotents.

At p(f,f)=f the same mark argument works with independent
inputs. No marked term can supply a binder or cover a visible
local head. Replacing surviving marks by the appropriate names
in the closed hole bodies cannot introduce any enclosing bound
name. This gives (2) openly. Use ρf=f in the same way. On closed
inputs the claims follow from (2), injectivity of J and the
common tree. In particular every closed value of each component
is a zero, ruling out an abstraction at free variables. A
retraction onto M₀ itself is ρ after J after the tuple of π_j.
No inverse to a coding of several terms by **one** zero is
required.

## 4. The comparison for any finite number of fields

Under §3, (1) holds for commuting u,v in M₀, with w **any**
closed class. We spell out the change to the single-coordinate
[two-colour proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/product-paths.md#1-a-comparison-with-two-colours),
since different components can now use different partitions.

Put x=πu, y=πv, t=πw. Coordinatewise x T t T y. C(x,y)=C(y,x).
For each output component j compare

    C_j(C(a,b),c)   and   C_j(a,C(b,c))

with 3h **distinct** permanent clean waits as the entries of
a,b,c. Use [finite choice §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/closed-associativity.md#2-two-ways-of-choosing-comparisons)
below. At a join mark the supplied waits and each whole copy
of a component of the inner C on each side. All are zero terms.
Copying under binders cannot feed a free name into one.
Advance outermost wait marks to clean stages. Such a stage
has no proper closed zero subterm. Hence wait marks across the
two histories are disjoint or coincide, the latter only at the
same letter **and** coordinate.

Make a vertex for each whole inner copy on each side and
an edge at a shared b entry. Whole copies on one side are
disjoint. Each edge has nested endpoints in the syntax tree,
allowing equality. At degree at least two the vertex strictly
contains each neighbour, so each neighbour has degree one.
Each connected component is a star or an isolated vertex.
A left vertex with a shared a cannot be inside any right
vertex, since a is exterior on the right. Symmetrically a
right vertex with a shared c cannot be inside any left one.
These two kinds cannot be neighbours, hence cannot lie in the
same component. Give a component colour 1 if it has the first
kind, colour 2 otherwise.

At each left inner copy choose the entries to replay as follows,
using the **whole** vectors indicated even if just one scalar
output is being copied. Use the same rule on the right.

    colour       left (a,b)       right (b,c)
      1             (y,x)             (x,y)
      2             (x,y)             (y,x)

Use exterior c=x on the left, a=y on the right. Every shared
position now requests the same value. In a position marked from
only one side put that side's request against the original wait
of the same coordinate on the other side. Abstract the resulting
slots in the common endpoint. The two evaluations of this program
give respectively

    C_j(C(x,y),x)      and      C_j(y,C(x,y)).                           (3)

Indeed an unmatched original wait replays to its displayed
reduct. On the active side project the outer computation onto
separate variables for each component of its inner call and
the exterior entries. At the end fill each copy of an inner
component with the starting component on its chosen vectors
and repeat the internal steps. This reproduces the chosen
reading even if a copy was made after interior steps. Each
scalar has the required beta value by C(x,y)=C(y,x). There
is no requirement to choose the same colour for different
copies of one scalar.

Use as the single c.e., beta-invariant condition on the 3h
pins existence of such a program, its finite slot list and the
two proofs of (3). Permit shared constants and pairs of the
form (x_i,pin_i) or (y_i,pin_i) in either direction, always
using the matching coordinate for the indicated letter. Finite
choice gives this condition with a=b=c=t. All corresponding
slots are T-related. This proves (3) coordinatewise in T.
Apply J, then associativity and commutation of u,v, to obtain
(1). The argument is an ordinary proof using the cited waiting
and erasure results. It does not assume open associativity.

## 5. Checks and limits

The independent review's local report has SHA-256
`e68abc913f36628b4eab03846ca2dc75aa5721f370b9bcf4697b6e2bd7757ac6`.
I checked the arguments above and replayed the following three
temporary inputs from formal/ with `lake env lean --stdin`
(Lean 4.33.1). All passed.

* R4_genericity.lean, `fbdb7ac5b44360ebf0e03afb74c798a2f007b3893904b4c3beeed6c48e1a46e0`,
  the normal endpoint test, composition laws and failed contraction.
* R4_sym.lean, `8a3c4c106d3eb1d94002cc97d7298dbcfd7dc48c9b850ee0e1f62e6dc704e737`,
  the auxiliary open symmetry Z a b = Z b a for a recursive swap.
* R4_theta.lean, `657dcae638cf709e87bc668800e2a69f57b5ed789dfe5fdaae8d1df45c987892`,
  open idempotence of Θ = Y(λt x.t(t x)). This example does
  have infinitely many zero values. After unfolding Y, also
  reduce under its two self-applied halves to obtain Φ = h h
  with h = λu x.u u (u u x) normal. The only step of Φ gives
  λx.Φ(Φ x). Weak head evaluation of Φ c always returns to an
  application with Φ at its head. With a normal closed c, each
  reduct of Φ c is a nonempty right-nested chain of reducts
  of Φ ending in c. For the simultaneous induction on reduction
  length, every binder reduct of Φ has body such a chain on
  the bound name. Start the binder case with the sole first
  step just given. Reducing inside a link preserves the chain
  and using a binder link inserts a nonempty chain by the
  shorter derivation of the binder. Thus the first nonapplication
  along the operand path recovers c. Idempotence is consistent
  with infinite image in the no-abstraction case.

These Lean checks do not prove the tree or tuple assertions.
The obstruction in extending §4 is that a field using local
names can consume an operand supplied by its caller. An exterior
entry can then end up inside an inner copy. This breaks the
star colouring proof. The separate list argument needs no
such colouring for its particular distance conclusion.
