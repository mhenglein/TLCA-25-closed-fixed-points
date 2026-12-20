# When does a whole column reach a fixed point?

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7893022784) · [Problem](../research/problem.md) · 20 December 2026

**The answer can encode any computably enumerable set W.** One
closed injective F and two distinct tagged fixed answers a,b suffice.
Construct uniformly computable complete histories hᵢ(n) such that

* all entries are aperiodic, on different integer orbits by column,
* the [signed separation test (1)](route-c-infinite.md#a-finite-set-and-one-array)
  holds simultaneously for every finite list of the seeds below,
* for any set I of columns, U_I contains a fixed point iff I meets W.
  In that case it contains infinitely many. Otherwise it is exactly
  the union of the integer orbits of those histories,
* for W empty, **every tagged seed is isolated from every other
  actual fixed class** in the signed test, even allowing all fixed
  classes as sources at once.

Here W is any set of natural numbers whose members can be listed
by an algorithm (c.e.). R_I is the reflexive transitive closure of all steps
P(a,b) → P(t,t) for closed binary P and t any entry of a column in I.
The arrow is a relation on closed β-classes. U_I consists of terms
reachable from **both** a and b by R_I. Each step is compatible with
application for its own t. The paths may vary all programs and levels.

This ordinary pure β example refutes a general inference from separation
and complete histories to fixed arrival. Its seeds do **not** exhaust
the fixed points. A proof using finite exhaustion remains open.

## The terms

Let δ = λd.d d, Ω = δ δ, F = λx.Ω x and R = λs q.q q s. The only
step of Ω repeats it. Hence F is injective by confluence. For a
closed normal tag t use the [Joint seeds](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/joint-seeds.md#1-two-kinds-of-marked-terms)
form with R x δ = F x openly.

    Vₜ = λv p f.f (v v t R δ)      Zₜ = Vₜ Vₜ      Bₜ = Zₜ t R δ
    Nᵢ = λx₁…xᵢ u.u               b = B_{N₀}       a = B_{N₁}

Every seed unfolds to Ω Bₜ. Each reduct has the grammar

    P ::= Bₜ | (λp f.f P) t R δ | (λf.f P) R δ
           | R P δ | (λq.q q P) δ | Ω P.

Indeed each outer contraction gives the next shape and all other
changes are inner steps or Ω loops. Thus each reduct retains Zₜ.
No reduct contains Zᵤ for a different tag. In the grammar the only
redex with two equal three-binder halves is Zₜ itself, as the codes
and tags are normal. Hence different tags give different fixed points.
All seeds are zeros, terms with no abstraction reduct.

Write ⟨u,v,w⟩ = λk.k u v w with fresh k. Use the [constant stream
construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/21a3509302577dc1b384559b953d516376cfcd5f/notes/marked-answers.md#1-the-hidden-stream)
with the index retained on every prefix.

    Lᵢ(x,s) = ⟨Nᵢ,x,s⟩              Aᵢ = λd y k.k Nᵢ y (d d y)
    Cᵢ(y) = Aᵢ Aᵢ y                 Cᵢ(y) = Lᵢ(y,Cᵢ(y))
    Dᵢ = λd x s.Ω (d d x ⟨Nᵢ,x,s⟩)
    Eᵢ(x,s) = Dᵢ Dᵢ x s             Eᵢ(x,s) = F Eᵢ(x,Lᵢ(x,s)).

For each i choose two [clean waits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/binder-return.md#a-waiting-program-with-a-specified-failure-path)
xᵢ,yᵢ returning a,b respectively if i enters W. Also return a,b
on finding a β proof of equality of the two texts. The latter event
is impossible since it would give a = b. Thus xᵢ ≠ yᵢ always.
When i stays out, each has cofinal stages with only one redex,
the waiting redex of the cited construction. It differs from all Zₜ.
This is uniform numerical self-reference, with no test for nonentry.

    hᵢ(n) = Eᵢ(xᵢ, Lᵢ(xᵢ,−)ⁿ Cᵢ(yᵢ)).

In particular F hᵢ(n+1) = hᵢ(n).

## Reading a state

Let V(i) consist of all Fʳ Eᵢ(x,s) with arbitrary closed x,s and
r ≥ 0. These regions are disjoint. At equal offsets the state retains
both x and s. Here is the full reduction argument.

Every reduct of Eᵢ(x,s) either has form Ω U with U a reduct of
Eᵢ(x,Lᵢ(x,s)), or ends in a reduct of s applied as the last argument
to an operator which can still reach a binder. Indeed before consuming
s the function is a reduct of Dᵢ Dᵢ x, which reaches a binder. When
s is consumed, reductions inside the pending binder replay after
substitution. To see this directly, Dᵢ Dᵢ first produces λx s.Ω (…)
up to Ω loops. Its body can reduce before either substitution, but
each such step remains valid after substituting the actual arguments.
After both applications the outer Ω cannot consume its argument.
This also proves these terms are zeros.

Given Eᵢ(x,s) = Eⱼ(y,t), unfold once on both sides and cancel Ω.
At a join of the new states the two cases cannot mix by confluence.
Peel equal outer Ω layers, strictly descending in the join, until
both are pending. The common last operand gives equality of s,t
with the same positive number of prefixes on each. Triple projections
recover i = j and x = y, then s = t by stripping all those prefixes.
For unequal forward offsets first unfold to equal offsets and cancel.
No V(i) meets a seed. A state can be advanced cofinally to a literal
Dᵢ Dᵢ below its Ω layers, impossible in the seed grammar. Indeed
Dᵢ contains an Ω redex and no seed reduct contains two such Dᵢ
halves applied to each other.

The prefixes of the stream Cᵢ(yᵢ) by xᵢ at different lengths disagree
at the first extra digit by projection since xᵢ ≠ yᵢ. Thus hᵢ(n)
are distinct for distinct n. Every Fʳ hᵢ(n) has integer index n−r.
Two such terms agree precisely at equal indices in the same column.
For comparison take a common forward offset m ≥ both offsets,
rewriting each term as Fᵐ hᵢ(n−r+m), then cancel. This proves
aperiodicity and identifies the whole orbit Oᵢ.

## Arbitrary programs and paths

The relevant cofinal endpoints after sufficiently many steps have forms

    Ωᵐ Bₜ,                   Ωᵐ (Dᵢ Dᵢ X S),

where Ωᵐ means m nested applications. In the first case one unfolding
extends complete development. In the second, fully develop the two
arguments and unfold the state once. This extends complete development
too since the only non-loop redex outside the arguments and Ω layers
is Dᵢ Dᵢ. Iterate. By the parallel reduction diamond these sequences
are cofinal as in the [waiting proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/binder-return.md#a-waiting-program-with-a-specified-failure-path).

For Oᵢ with i outside W we can in addition ensure **no** Zₜ occurs
at the state endpoints. In each round advance each copy of a wait
to a clean next stage and unfold the tail Cᵢ once, advancing its
argument too. These extend the complete developments of the data.
In the resulting finite prefixes, stream tail and outer state, the
only redexes are Ω, Dᵢ Dᵢ, Aᵢ Aᵢ and the wait redexes. None is Zₜ.

For a step in either direction, join its starting value to the
appropriate endpoint above. On the program side mark only the
two supplied arguments, which are closed zeros. Every exterior step
carries zero or more copies. No copy can supply a binder. A step
inside a copy leaves it a reduct of that same input. Thus at the
endpoint the disjoint surviving copies can be replaced by the two
new inputs according to origin. Replay exterior steps, ignoring
steps internal to the copies. This gives the other value of the step,
even under binders, since the replacements are closed. Constants
inside the program are unmarked.

* Starting at a or b, a surviving supplied seed can occupy only
  a whole suffix of its own class below some l outer Ω layers.
  Proper application prefixes of Bₜ
  reach binders and the remaining proper subterms are normal.
  Ω itself has no seed. The suffixes are nested so at most one
  mark remains. A forward step either stays or gives Fˡ hᵢ(n).
  A reverse step stays, since no supplied history belongs to the
  seed class or to Ω.
* Starting in V(i), a forward step at any column or a reverse step
  at j ≠ i stays in V(i). A survivor must be inside X or S. A whole
  suffix is in V(i), the proper application prefixes of Dᵢ Dᵢ X S
  reach binders, and the closed subterms inside Dᵢ are normal or Ω
  apart from Dᵢ itself. Neither a seed nor a history is Ω.
  Replacing inside the two arguments leaves the state form intact.
* Starting in Oᵢ for i outside W, **every forward step is an identity**.
  A surviving seed would contribute Zₜ at the clean endpoint.

Thus from b any signed path with forward columns I and reverse
columns disjoint from I stays in {b} ∪ ⋃{V(i) | i ∈ I}.
This proves separation from every other seed.
For I disjoint from W, forward paths from a or b can only stay or
enter an Oᵢ for i in I and then stay. Conversely each Fʳ hᵢ(n)
is directly reachable from each seed a,b by a projection followed
by Fʳ. This proves U_I = ⋃{Oᵢ | i ∈ I} in that case.

## Positive columns

If i enters W, every hᵢ(n) is still aperiodic. But hᵢ(0) now equals
Eᵢ(a,Cᵢ(b)). In a single step at t = hᵢ(n) this reaches

    Eᵢ(t,Cᵢ(t)) = F Eᵢ(t,Cᵢ(t)).

Use the program (X,Y) ↦ Eᵢ(X,Cᵢ(Y)). These fixed points are distinct
by state recovery. Each is reachable in two steps from both seeds.
One step from a seed gives only itself or an aperiodic value by
the suffix argument. Thus even the two-step test from both seeds
has exactly the same answer as the unrestricted path test here.
For computable columns the existence of a fixed point in the
single-column set Uᵢ is itself c.e. by finite proof search.
Taking W to be the halting set gives a complete c.e. test for this
one F, while the seeds alone already give infinitely many fixed points.

## All fixed classes as sources

See [Signed separation with every finite menu present](route-c-payloads.md)
for isolation even with arbitrary closed terms printed inside the operator.

Keep the array. Let I avoid W and J be disjoint from I. Strengthen
each step at t to allow a program on **any finite tuple of F-fixed
inputs**, all changed to t. Use I forward and J backward.
From any Bₜₐ₉ the exact reachable set is

    {Bₜₐ₉} ∪ ⋃{Oᵢ | i ∈ I}.

Every fixed input is a zero since it equals its Ω application.
At the seed endpoint, the suffix argument therefore applies to all
supplied inputs at once. A nontrivial exit must be a forward move
replacing one suffix. All indicated orbit members are reached directly
by changing the seed under a power of F.

At the clean endpoint of Oᵢ the only closed zero subterms are

1. suffixes in Oᵢ, including the full term,
2. Ω itself,
3. the whole clean wait stages.

Indeed the state prefixes reach binders. The prefix triples have
variable heads inside their binders. The stream Aᵢ Aᵢ y and Aᵢ Aᵢ
reach binders, and Aᵢ is normal. The clean stages have no proper
closed zero subterms by the cited waiting result. This accounts
also for occurrences inside X and S, using the chosen finite prefixes
and stream tail. Here the full state suffix after stripping any number
of Ω layers belongs to Oᵢ by the history equation.

None of the three types is fixed. The first is aperiodic and Ω
cannot equal Ω Ω. A permanent wait is outside the image of F.
Otherwise a join with Ω u continues to a clean stage, which would
have to contain Ω despite its only redex being the different waiting
redex. No entry of a column in J belongs to any type either. It is
in the image of F, differs from Ω, and has a different orbit.
Thus neither direction can change the term, by the same marked
replay. This proves the formula and hence isolation from **all**
other fixed classes. Reversing a path interchanges the signs, so
for W empty the isolation holds in both directions.

For forward steps alone, even the common upper bounds of the whole
fixed set are exactly the indicated orbit union. Every fixed point
can change under a power of F by the same direct steps. The starting
seed itself is excluded by applying the formula at a second seed.
This works also with just one chosen seed and any different fixed
input as the generating pair. Indeed a step ending at the seed
cannot have a different start by the reverse-step argument there.

The starting seed matters. For any index r let M(z) = Eᵣ(z,Cᵣ(z)).
It is injective and always fixed. Even with W empty, the single
step M(a) → M(hᵢ(0)) changes one genuine solution into another.
Thus isolation at the seeds is compatible with nontrivial changes
elsewhere in the very same fixed set.

[Checks](../experiments/route-c/orbits.py) replay 18 history unfoldings
and fixed joins with two reducers and compare 900 bounded reducts.
They also check the closed application shapes in 12 finite displays
with dummy normal wait code. They do not check the general proof.
The open question is how
**finite exhaustion** changes the possible paths.
