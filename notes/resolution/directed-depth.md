# One-sided readings of a free depth

23 December 2026. #149 and #150. Base ef7047f. Is the price on just
one arm in [Free depth](free-depth.md) either bounded or maximal up
to a constant? First identify what a missed copy at the endpoint
means as an open equation. To test its necessity, use a variable in
the place of every advanced zero on the bounded arm. To test the
converse, pass between finite iterates and the same closed fixed
point. Then check which displacements between powers can occur
without an open power law. In particular test a periodic example
and a nonperiodic example rather than assuming a bounded direction
gives equality. Do not use any presumption about the count.

## Two signs

For one direction use a binary operation D with D(x,y) reducing
to D(x,D(y,y)), and F(z)=D(q,z). For the reverse direction use
D(x,y) reducing to D(D(x,y),q), F(z)=D(z,z). In both constructions
take q to be the indicated fixed point of F by self-reference.
First check the equations. Then test the same question with one
operation supporting both comparisons. Search on trees with one
unfold rule for the binary node D and q = F(q). A witness must
consist of finite expansions and specialization of some z leaves to
q. Independently test non-equality by an invariant that survives
arbitrary beta reductions, not only the tree steps. A failed
bounded search is unknown. If this gives distinct open powers,
check the actual fixed count before using it as a control.

## Directed theorem

Use the notation of Free depth. All equalities are finite pure beta.
For any closed F and closed contexts G,H the following conditions are
equivalent, where t,v,z are fresh free variables and the templates
C,E are closed apart from their two input letters.

1. For some k and E,

       E(z,z) = G(Fᵏ z),                 E(z,q) = H(Fᵏ z).            (1)

2. For some C,

       C(t,t) = G(V(t)),                 C(t,U) = H(V(t)).             (2)

3. Along the fixed ray of Free depth with b=c, the directed price
   d(G(Wₙ),H(Wₙ)) on the G side is bounded independently of n.
   Here W was any spelling of q. It even suffices to have unbounded
   savings n−d on one such ray.

If they fail, d ≥ n−O(1). If the two closed images at q coincide
the price is then n+O(1), otherwise infinite. On the cofinal rays
replace the bounded upper estimate by O(1+h(n)) and the lower by
n−O(1+h(n)). For a packet precompose the two readers with its
open template as in Free depth.

**From (1) to (2).** Use C(t,v) = E(V(t Pᵏ),V(v Pᵏ)), with
superscripts here indicating repeated operands. The finite unfolding
gives Fᵏ(V(t Pᵏ)) = V(t), and V(U Pᵏ) = V(U) = q.

**From (2) to (1).** We need a presentation in which each surviving
letter belongs to a whole call. From G(V(t)) take waves ending at

    Bₘ[(R (t a₁ … aₘ) Fₘ Pₘ)],            Bₘ[z] = G(Fᵐ z),             (3)

with no t in Bₘ, all aᵢ reducts of P and Fₘ,Pₘ reducts of F,P.
Initially B₀=G. One wave takes a full development, then supplies
the three arguments to the newly exposed binders at every indicated
call. The half of R is normal, the call is an application and the
free letter cannot supply a binder. Thus development is literally
development on Bₘ and on the filled calls. We get Bₘ₊₁ by inserting
the developed Fₘ applied to the new hole in the developed Bₘ. The
next call has one more operand on t and carries the developed Fₘ
and Pₘ. These waves are cofinal by the parallel triangle, so C(t,t)
reaches some (3).

Replay that path from C(t,v). Identifying two free variables could
not have created a redex. The resulting copies can have different
colours, but each whole call in (3) has exactly one such letter.
Replace the two groups of calls by separate holes in Bₘ to get B.
Now specialize v to U. All the v calls give q, leaving

    B(z,z) = G(Fᵐ z),              B(V(t Pᵐ),q) = H(V(t)).

By the free depth theorem the latter gives B(F^(N−m) z,q) = H(Fᴺ z)
for some N ≥ m. Take E(z,w)=B(F^(N−m) z,F^(N−m) w), k=N.
The disjointness at a completed wave matters. At an arbitrary
endpoint an iterator can still be waiting for its two arguments.

**From (2) to a price bound.** First use exactly V(Uₙ) where
Uₙ = u (Dⁿ P), D denoting full development. Specialize the fixed
open comparisons to pass from G(V(Uₙ)) to C(Uₙ,Uₙ) and from
C(Uₙ,U) to H(V(Uₙ)) at bounded prices. The directed price from
C(Uₙ,Uₙ) to C(Uₙ,U) is zero since U reduces to Uₙ. Use the
directed triangle. For the rays of Free depth use level c+n and
spend at most b extra rounds to advance the target through the
exterior and the operators u. Advancing the source costs nothing.

**If the price is small.** Repeat the marker comparison of Free
depth, now bounding only the G arm by a. If c+n > b+a+O(1), each
surviving H marker must coincide with a G marker. The large right
child of an H marker cannot contain the corresponding child of a
G marker properly, and is too large for the rest of the G endpoint.
There may be extra G markers. Open the common ones to t and the
extra ones to v to obtain C(t,v). On identifying the variables,
the lifted G path gives the first identity (2). On restoring U
in the extra positions, those restored terms reduce to the actual
extra markers. The lifted H path therefore gives the second identity.
Prepend the open b rounds in both cases. This proves necessity and
the stated alternatives, including no need to identify the two
directed endpoints.

### Comparing powers

Take G,H to be the ith and jth powers of F. Condition (1) depends
only on j−i. It is invariant under adding the same exponent to
both, increasing k if needed. The set of passing differences is
an additive submonoid of the integers by the bounded-price
characterization and the directed triangle. For composition move
the three exponents high enough to be nonnegative and use the same
ray. In particular if both 1 and −1 pass, **every** direction
between any two fixed powers has bounded price. This does not imply
an open power law.

For a periodic control take the map sending z to the Church pair
of its second and first projections. All positive powers of the same
parity agree openly. No odd displacement passes. Indeed project a
putative (1), first increasing k to make both exponents positive.
We would get a term B with B(z,z) = z K and B(z,q) = z K′, or
vice versa, K and K′ the two selectors. The former right side is
normal. Its reduction lifts from B(z,z) to B(z,v), with just the
head letter undetermined. Substituting q gives either the old
normal form or a closed term, both impossible. Every diagonal pair
is fixed, giving the infinite count here.

## Both directions without any periodicity at a free input

Here and below **D denotes a new binary operation**. Use

    W_q = λr x y.r r y (r r (r r x q) y),
    D(x,y) = W_q W_q x y,             F x = D(x,q),      G x = D(q,x).

Take q = V_F(U), where the subscript specifies the operator used
in Free depth. This simultaneous specification is ordinary finite
syntax. Set F_p to the displayed operator with p in place of q,
J = λr.V_{F_{r r}}(U), q = J J, and use F_q. The one-step expansion
of q gives the required identity. In particular F q = q. For a
literal template F use its abstraction at the argument to V.

There are three head contractions in the law

    D(x,y) = D(y,D(F x,y)).

It gives F x = G(F² x) and G x = D(x,G x). Thus

    F x = D(F² x,F x) = D(F x,D(F³ x,F x)).

Take E₊(x,y) = D(F x,D(F³ y,F y)) and E₋(x,y) = D(F³ y,F² x).
They give

    E₊(x,x) = F x,      E₊(x,q) = F² x,
    E₋(x,x) = F² x,     E₋(x,q) = F x.                              (4)

So every direction has bounded price on the first rays. Nevertheless
the least maximum of the two prices in a **single** join is n+O(1)
between any different powers. To show that assertion it remains to
separate open powers in actual beta calculus.

### A weight that survives all the internal contractions

For integer triples use the linear maps

    a(i,j,k) = (−k,−i−k,−j),         b(i,j,k) = (i−j,−k,−i).

Both compositions give the identity, and a+b²=b. Assign arbitrary
weights to free variables. Evaluate a binder with its bound variable
given zero and multiply the result by b². Evaluate an application
M N as a² times the weight of M plus b times that of N. A binder
is balanced when giving its variable weight w instead of zero adds
b w in the body for every assignment. Substitution evaluates by
assigning the operand's weight to the substituted letter, by
structural induction. Thus reducing a redex with a balanced binder
preserves the weight.

Here are the exact allowed expressions to avoid assuming that all
beta reductions in the ambient calculus are balanced. Use types k,
taking k ground arguments to ground, with 0 ground.

* Ordinary variables and arbitrary closed terms have type 0.
* A whole W_p W_r with arbitrary closed p,r has type 2.
* One may apply type k+1 to type 0 and abstract a ground variable
  from type k when the binder is balanced.

This grammar is closed under ground substitution by the weight
substitution identity. An application of a type-2 primitive to two
arguments X,Y has weight a X+b Y in terms of their weights. A step
inside a closed ground term keeps weight zero. Inside a primitive
one can develop the closed parameters separately or fire the root.
Firing it produces λx y.D′(y,D′(D′(x,p′),y)), where D′ uses the
developed right half twice and p′ is the developed first parameter.
Its body has weight a x+b y, since ba=1 and a+b²=b. The inner binder
is balanced and so is the outer since b²a=b. It still has weight
zero as a closed term. In an ordinary application the operator has
positive type. If it is a literal binder the grammar therefore gives
a balanced abstraction. Reducing inside any binder preserves balance
since the induction gives weight equality under every assignment.
This proves preservation of type and weight under arbitrary parallel
steps, by induction on the derivation. No condition on reductions
inside the closed parameters is necessary.

It follows by Church-Rosser that equal open powers have equal weights.
At a variable of weight (1,1,1), the ith power has weight aⁱ(1,1,1).
All entries have the same strict sign, alternating at every step.
The absolute value of their sum increases by the absolute value of
the third entry. Hence the powers are pairwise inequivalent, for
**any** closed q in the definition of F.

### Actual fixed classes

The operator just constructed has **countably infinitely many**
closed fixed classes. For j≥1 write Kⱼ = λx₀ … x_{j+1}.x₀,
Aⱼ=Ω Kⱼ, T=λr m.r r m P and Uⱼ=T T Aⱼ. Then Uⱼ = Uⱼ P.
So V_F(Uⱼ) is fixed. Each original term, including the knot
defining q, is lambda-I if Ω K and Ω Kⱼ are treated as atomic
constants. In particular P = Ω K Z, with Z lambda-I. Both
constants have only a self-step and neither supplies a binder,
so all reductions lift, preserving lambda-I and at least one
Aⱼ. On restoring the atoms the only unused binders are inside
the K or Kⱼ there. A closed Kᵢ with i≥1 cannot straddle a
boundary of a restored atom, since the containing atom has an
application at its root. The K and Kⱼ contain no other such
closed Kᵢ. Thus any endpoint still contains Kⱼ and no Kᵢ with
i≥1 different from j. Confluence separates the whole family.

### Checks and remaining question

The exploratory [search](../../experiments/resolution/two_directions.py)
used Python 3.12.5, no randomness, with arguments 5 4 14 (at most
five binary nodes in a rule, four expansions per side and fourteen
nodes in an expanded state). SHA-256
572931c1078fbde5b0276abfa1ea3d21d54f9d90b1a59f13b71e35872653cf9a.
It returned rule (y((x0)y)) with F=(x0) and weights (3,2) mod 5
at filtered candidate 193. This is a discovery aid, not a registered
experiment or an exhaustion claim. The calculations (4) and the
integer weight proof are independent of its matching and modular
filters. The two initial one-direction tests come directly from
D(q,z)=D(q,D(z,z)) in the first, replacing one z by q, and
D(z,z)=D(D(z,z),q) in the second, replacing one input in F².
The combined example supersedes these tests.

External Weight.lean, SHA-256
4df1c0d74f3cebef8174c3870efb63e5108d3d0292ce7578aa490e3117001827,
passed on Lean 4.33.1 from formal/ with lake env lean --stdin.
Mass.distinct checks all powers for any closed q in the actual
untyped calculus, with propext, Classical.choice and Quot.sound.
Mass.both checks (4) assuming F(q)=q in the ambient alphabet, with
propext and Quot.sound. The knot supplies that hypothesis by
congruence and weakening. The ray characterization, knot and
closed count here are ordinary proofs.

The proposed inference from separate small prices to a short joint
comparison thus fails even on an actual fixed class with all open
powers different. It remains open whether an operator with a
finite non-singleton fixed set can satisfy (4) at its generic q,
or can exclude one of its two directions.
