# Recovering an input hidden in an endless computation

24 December 2026. #149. Draft base ad28ad1. Pure beta.
Based in part on an independent Opus 5.5 investigation, third
round on operators and actions, report §§6–7,10. See §7 for
the division of work. All terms and inputs in equations of
operators are closed unless a variable is explicitly left free.

## Question and test

The investigation asked when parameters can be recovered through
arbitrarily long powers of F. A left inverse permits an immediate
use of [C012](../../research/claims/C012.md). Is it enough that
the parameter is recoverable on syntax by a proof search, even
when no lambda program can demand it? An arbitrary injective
operation has such a search, and [C010](../../research/claims/C010.md)
warns against assuming this suffices.

First test a finite rotating list of arguments. A permanent
address need not exist. Look for an exponential lower bound on
the material **outside** one supplied input. The first hazard
is that different reductions to a common unlabelled term need
not identify any of the same original nodes. Check simultaneous
projection and its counting step in temporary Lean. As a control
try to make the lower bound hold for an arbitrary number of
copies even at one depth, using the list in [Ranked paths](ranked-paths.md).
For the full question one still needs to derive a violation
from two distinct fixed points.

## 1. Parameters that can be read by a closed program

Here is the Opus criterion. Suppose for every fixed class V of F,
at arbitrarily large positive n, there are closed e,t,H with

    e t = V,                H(Fⁿ(e z)) = z                                (1)

for all closed z. The data can depend on V and n. Then F has
infinitely many fixed classes. It suffices to check (1) at Ω and
one d different from Ω. Take I = λx.x and Ω = (λx.x x)(λx.x x).

Indeed a closed program fixing Ω and d acts as the identity at
a free input z. A join with Ω is a reduction to literal Ω.
Lift it with z free, as Ω supplies no binder and only stutters.
The result is z or Ω since no proper subterm of Ω is itself Ω.
The latter case contradicts the test at d. The same proof for
several variables set to Ω gives Ω or a single variable. Testing
one coordinate at d, the others at Ω, can force that variable.

Under finite count we have a fixed point V, an integer p ≥ 1 and
a term M with

    M(x,V) = Fᵖ x = M(V,x)                                               (2)

at a free x. Use the [open proof](nested-guards.md#2-a-source-of-changes-in-each-late-image)
by joining the calls with two distinct normal tags and cutting
both groups. At n ≥ p postcompose by F^(n−p). Precompose in the
two arguments with e, postcompose with H, and use e t = V. The
result would return z on both (z,t) and (t,z), contrary to
[noClosedAxes](../../formal/FrontierResearch/Probes.lean#L182).

Any nonempty composition of the rotations in §4 is beyond this
test if it is the entire output through which one would have to
read. All the outputs have no abstraction reduct. A closed
observer cannot send two such terms to I and Ω respectively.
Lift its reduction to I through the first supplied term, treating
the term as opaque since it cannot supply a binder. If a surviving
copy were in the normal result it would be a closed subterm with
no abstraction reduct, which is impossible there. Thus the
reduction still works on the second input.

## 2. Simultaneous projections of one expression

Color every application and abstraction by a natural number.
Zero denotes a blank and one denotes red. Variables have no
color. In a contraction erase the application and binder being
contracted, carrying all surviving node colors with the nodes
and copying colors under substitution. No contraction tests a
color. The ordinary parallel proof of confluence goes through
on this syntax, including renaming, substitution, the root
case against a kept application, and the two root steps against
one another. In particular any conversion with only blank
nodes lifts through insertion of an arbitrarily colored term
for a free name. This does **not** license assigning arbitrary
colors to corresponding constants in a conversion.

Use πᵢ to turn just color i red and leave all other colors
blank. Given a term T with colors and finitely many red and
blank terms Pᵢ, suppose

    πᵢ T = Pᵢ                                                            (3)

in colored beta for each index. There is a **single reduct** R
of T such that each πᵢ R is a colored reduct of Pᵢ. Moreover
one can start with **any chosen reduct** of each Pᵢ. Take the
respective joins and lift the paths out of πᵢ T to T, using the
same contractions, since projections change no redex. Use
confluence on T with **all** colors still present. Project the
resulting common reduct to get the claim. It holds also at every
further reduct reached from R.

For example, suppose all Pᵢ are the same P, and no reduct of P
loses red altogether. For b different indices, R contains all b
colors. Every further reduct still contains them. In particular
one reduct of P has **at least b−1 blank nodes in every further
reduct**. To see the quantifier over all continuations, take π₁ R
and lift any proposed continuation back through π₁ before counting
the other colors. A bound on the number of blank nodes achievable
cofinally in P would bound b. Counting can also be restricted to
a set of addresses chosen solely from the uncolored spelling.
If every reduct of P has a red node in that set, at the common
endpoint its cardinality must be at least b.

## 3. Exponentially many projections

Use V,p from (2). Let W be any red and blank expression which
becomes a representative of V on forgetting colors. Let H be
**any** closed observer. Use F and H with blank nodes. Then

    P = H(Fⁿ W)

admits (3) for b = 2^⌊n/p⌋ distinct indices at once, with every
Pᵢ = P. There is no assumption of a closed decoder.

Use a full binary tree of height h = ⌊n/p⌋ with blank M at each
fork. At each leaf put W with red changed to a distinct positive
color. Apply the remaining n−hp iterations of F above this
tree, then H. Project onto one color. Every subtree off the
path to its leaf equals blank V by induction and (2). Along
the path apply (2) with the actual colored argument in place
of x. This is valid by open substitution. It gives (3).

In particular, at every n and even with varying W,H, **either**

* P can lose every red node, **or**
* some reduct of P has at least 2^⌊n/p⌋−1 blank nodes in every
  further reduct.

If F has two fixed classes distinguished by H, and W is the
all-red literal tagged call giving V in (2), **the first alternative
is impossible**. Mark the whole call in P. At each succession step
of [the call](nested-guards.md#2-a-source-of-changes-in-each-late-image)
the next call is made entirely of red applications and binders.
If all red disappeared then no whole call would survive. Reading
the calls during that reduction as either fixed point would give
the same final uncolored term, contrary to the two values at H.
This works even if V supplies binders. If V is a zero it works
also with every all-red spelling by replay outside whole copies.
For arbitrary choices of input and observer the alternative of
losing red is essential.

A bounded-cost version holds for a fixed choice W equal to V on
forgetting colors **literally**. There is a constant c depending
only on the two open joins in (2) and the blank join Fᵖ V = V.
The simultaneous projections hold at one reduct of P reached in
at most c h parallel rounds, with the convention that h = 0
requires no work. Here are details of the estimate.

Measure colored beta equality by the minimum sum of parallel
rounds to a join. It satisfies the triangle inequality by the
parallel rectangle and is nonincreasing under a common context.
Simultaneous changes in subterms use at most the maximum of the
left costs plus the maximum of the right costs when given their
individual joins. To avoid a doubling of costs in induction,
use separate upper bounds for the two arms. At a blank subtree
compare with V, at a subtree containing the selected red leaf
compare with F^(p j) W at height j. Join both children first
using the same two arm budgets. Next use the fixed fork join
(2) on the selected path or M(V,V) = V off that path. Rectangle
composition adds upper bounds separately on the two arms.
Thus at height h both arms cost at most a·h for a fixed a.
Postcomposition changes neither budget.

Take a·h full developments of the multicolored tree including
the outer program. This commutes with projection and reaches
a reduct of every chosen join by the parallel triangle
[argument](../../formal/FrontierResearch/FastestPoint/Development.lean#L43).
The paths from those joins to these projections can be taken
in at most a·h rounds. For one round use the triangle completion.
For k+1 rounds project the k remaining rounds over the first
completion and apply the k-round result at the first development.
Hence P reaches each such projection within 2a·h rounds. The
blank-node bound, when applicable, now holds at **every** reduct
after 2a·h rounds of full development of P, since the corresponding
projection reduces to this development in colored syntax.

Unlike the [replication bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/replication-rate.md),
this counts the complement of an input traced by its own node
origins and supplies common projections of the actual colored
power. The older bound keeps particular editable calls and gives
a linear count at **constant** development cost. Neither price
bound is a claim of vanishing width on the general problem.

## 4. A hidden input on a moving cycle

For k ≥ 1 put

    Dₖ = λd x₁…xₖ.d d x₂ … xₖ x₁
    Rₖ(z) = Dₖ Dₖ z I … I                 (k operands after Dₖ Dₖ).

In the k = 1 case the body ends d d x₁. Allow a finite list
of such wrappers, with R(z) the nested result and the empty
list returning z. Let s be the sum of the k's.

**Two-test theorem.** Suppose for every closed fixed class V of F
one can choose e,t,H and R at arbitrarily large positive n, with

    e t = V,           H(Fⁿ(e Ω)) = R(Ω),          H(Fⁿ(e I)) = R(I),       (4)

such that log(1+s)/n tends to zero along the choices for that V.
Then F has infinitely many closed fixed classes. A sufficient
special case is F Ω = R(Ω) and F I = R(I) for a single list R.

First check the rotations. With arbitrary operands each wrapper
takes k+1 head steps to turn its arguments by one position, with
no other change. These simultaneous turns in all wrappers,
together with one full parallel development in the innermost
argument, are cofinal. Initially only the Dₖ Dₖ redex in each
wrapper and any redexes in that argument are present. Develop
all of them from inside out, then finish the turns at the new
binders. This path begins with a full development of the term.
After as many such paths as there were parallel rounds in any
competing reduction the result is past it by the same triangle
argument. The extra steps at each turn cause no problem since
one can project the remaining competition past them.

Thus R(Ω) and R(I) have cofinal literal returns to themselves,
taking a common multiple of the lengths. They differ. Replace the innermost
argument of R(Ω) by a variable u. Assign u a ground type o
with weight one, as in [Ranked paths §3](ranked-paths.md#3-a-certificate-for-a-uniform-bound).
Give each Dₖ recursive type T = T → o ⊸ … ⊸ o ⊸ o (k linear
arguments), treating the other I's at ground type. Every reduct
keeps one u. It cannot apply u since the operator must have
positive height and a ground exception cannot cover u. Consequently
every reduct of R(Ω) still contains literal Ω. Indeed its internal
steps just stutter, and all other steps lift to the skeleton.
A join with R(I) could be advanced to R(I) by the cofinal turns
on that side, and R(I) has no literal Ω, a contradiction.

From (4), a reduction starting at H(Fⁿ(e Ω)) can reach literal
R(Ω). Lift it at a free variable z as in §1. The endpoint must
be R(z) or R(Ω). Indeed there is exactly one occurrence of Ω
in R(Ω), since each Dₖ is normal and has at least two binders.
The latter possibility contradicts the I test. Thus

    H(Fⁿ(e z)) = R(z)                 openly.                            (5)

Under finite count take V from §3. Choose W to be e applied to
an all-red t, with e and the application blank. By (5) the colored
class H(Fⁿ W) has the presentation R(red t), with every wrapper
blank. Every reduct of this presentation can reach a rotation
with just a reduct of t in its designated slot and all nodes
of that reduct red. This uses the cofinal turns again. A closed
term has at least one application or abstraction. Hence red
cannot vanish. Also at each such turn the number of blank nodes
is at most 10s by counting the two Dₖ halves, the application
spine and the k−1 copies of I at each layer. Section 3 gives

    2^⌊n/p⌋ − 1 ≤ 10s,

contrary to the hypothesis. For the special case first obtain
F z = R(z) at a free z by the two tests. Iterate, using e and H
the identity. The sum of lengths grows at most linearly.

As soon as a wrapper is present the head computation never
terminates and every pushed operand is eventually consumed.
No stable argument of a permanently pending application is needed.
Even a method selecting the original argument at one fixed
address in every reduct would miss the rotations when k > 1.

## 5. Why counting all red copies is insufficient

The complementary bound in §3 can hold with only **one** red
node surviving. Use J of [Ranked paths §4](ranked-paths.md#4-a-typed-idempotent-with-one-closed-value),
choosing the front entry at zero to be I and enumerating all
closed terms at the later indices. The back is I as before.
Let F = J. Its closed range and fixed set are the singleton
V = J I. Choose W = J(red I), interpreting only the inner I as
red, and H the identity. Every reduct of J z contains a
single unapplied z, by the ground-type and mass argument of §4
on J z. Thus for **any** inserted term, reductions outside the
insertion lift to J z since nothing can consume the insertion
as an operator. Induct on the wrappers. The red I remains whole
and its binder is the only red node in every reduct of Jⁿ W.

The number of simultaneous projections available for W itself
is unbounded. Under the outer binders write a finished root with
b−1 children of the form H₁(I) on its tail, then the original
tail G(0), as in the definitions of J. Give a different color to
each of the b payloads I including the root entry. Projection
onto any one of these colors gives W in colored beta. To have
the selected red I at the root, use just back expansions. For
the jth child, use j front expansions and the remaining number
of back expansions. Each front inserts the old value as first
child and puts blank I at the root. All the reductions of the
closed enumerator in these entries may be taken blank. This
also gives the same projections for every Jⁿ W by applying the
blank context Jⁿ. This example does not address the additional
requirement that there be a second fixed class.

## 6. Consequence for a monoid with finitely many idempotents

The investigation also checked the following application of
observed finite views. Let ρ be a closed retraction onto a monoid
M with product given on all closed inputs by p x y = ρ(x)·ρ(y).
Write 0 and 1 for an absorber and identity. The fixed classes of
S x = p x x are exactly the idempotents of M. If their total
number is finite, then for every closed d and closed observer H,

    H 0 and H(ρ d) have all the same finite views of C004.

Use the observer λx.H(p x d) on 0 and 1, both fixed by S.
This argument gives even equality of the Berarducci trees by
the [periodic result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/divergent-cost.md).
In particular either every member reaches a binder or none does.
The hypothesis is a finite number of idempotents, with no bound
on the number of elements. No inference of beta equality follows.

## 7. Checks and limits

The independent third-round orders report has SHA-256
3122044263b816595359a4ed1fb787c5946f08823614eaa4777273db16be666f.
Sections 1 and 6 above are the selected results from that report.
I checked the quantifiers and replayed all six of its external
Lean inputs from formal/ at ad28ad1 using Lean 4.33.1, lake env
lean --stdin. PASS. In particular R3_family.lean checks the form
with the parameterization allowed to depend on n, SHA-256
0986bdbf26f1d4d63fe66b697c59bd83927c85a0959753ffdaea0168f0e1e840,
and R3_monoid_views.lean checks the finite-view implication,
668162f6f2ff4aeab815c1a523cb4598ee75381034462641d1e36ae6fcd6454e.
The generalization in §§2–5 is separate and pending review.

For those sections the external Paint.lean adapts the project's
parallel confluence proof with natural-number labels on nodes.
SHA-256 84531a494a649c94c0a625f1ffa65da29b81adbc16e03f5d661d4c470e6f9dff.
Same command and version. Paint.pack and Paint.quota check
simultaneous projection to an arbitrary finite list and the
eventual lower bound from nonvanishing, given the colored joins.
Reported axioms propext, Classical.choice and Quot.sound. These
tests do not check the construction of the joins, the full
development budget, or the rotating application. Those are
ordinary arguments.

The remaining question is what forces a failure of simultaneous
projections given an additional fixed point. The proof here
does not extract any persistent colored feature from a general
pair of inequivalent points.
