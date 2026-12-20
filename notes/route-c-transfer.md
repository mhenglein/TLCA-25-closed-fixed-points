# A third point chosen from syntax may have to fail on every other test

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7889590183) · [Question](../research/problem.md) · [Checks](../experiments/route-c/transfer.py)

**Ordinary claim.** There is a computable array of closed triples
(Gₖⱼ,aₖⱼ,bₖⱼ) with two distinct fixed classes and infinitely many
other fixed classes at **every** entry. For a fixed k, call an answer
at j transferable if some expression T(g,a,b) gives that answer and
has a positive period at even one other column l ≠ j. Periods are
under the respective operators. T may be different for each answer,
use all the syntax as constants and ignore any inputs. It need not
be exhibited. All equations below mean finite λβ.

* Infinitely many extra classes at each entry come from ordinary
  fixed-point combinators, so transfer even to all columns.
* Yet any partial computable procedure on k, even reading the array
  and the proofs, eventually fails to list **any transferable extra
  class** at column zero. This allows any finished finite list of
  terms, including wrong guesses. The cutoff depends on the procedure.
* A correct list on even an infinite domain of k, with no errors
  on that domain, computes the halting problem. The halting problem
  suffices to give a single escaping fixed-point combinator at every k.
* There is an easy computable extra point at every entry. More
  strongly, **every** successful extra point on any computable list
  at column zero, for all large k where it finishes, has the same
  restriction. Every expression giving it fails even a period test
  on the first projection at every other column.

Thus reading syntax and changing the expression at every input
cannot in general select a third point among even the infinitely many
available ordinary choices. Any unrestricted algorithm has to handle
the last case. This does not exclude such an algorithm or settle Q001.

## Two coordinates

Use two ordinary results at the linked revision.

1. Take the triples (Fⱼ,Aⱼ,Bⱼ) of [Fixed portfolios §§1–4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/fixed-portfolios.md).
   Each Fⱼ is injective and has an effective sequence of distinct fixed answers
   starting at Aⱼ,Bⱼ. If an expression in those three inputs gives
   a periodic answer at two columns it gives a named answer at both.
2. Take (Hₖ,dₖ) from [Tuple escape §§1,3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/tuple-escape.md#3-one-sequence-for-all-procedures),
   called (Aₖ,dₖ) there. Hₖ dₖ = dₖ. For every partial computable
   finite menu on k, all its Hₖ-fixed entries equal dₖ for all large
   k at which it finishes. Also if any machine e ≤ k halts at time t,
   every Hₖ-fixed answer of code ≤ t equals dₖ. The first property
   uses a child computing the maximum code of the menu. Both use
   only finitely many announced terms at each k.

Let L,R be the first and second Church selectors, ⟨x,y⟩ = λs.s x y.
Suppress k. Put

    Gⱼ x = ⟨Fⱼ(x L), H(x R)⟩,    aⱼ = ⟨Aⱼ,d⟩,    bⱼ = ⟨Bⱼ,d⟩.

A fixed term is a pair by its equation. Each projection of a
periodic term is periodic, by applying the selector to its iterate.
A fixed answer transfers **iff** its first projection is Aⱼ or Bⱼ.

Indeed for any representation T form the single expression

    T(λx.⟨f(x L), H(x R)⟩, ⟨a,d⟩, ⟨b,d⟩) L

in f,a,b. All constants, including H,d and any data inside T, stay
the same. A period of just this first projection at a second column
suffices by 1. Conversely if the first projection is named, pair
that projection of the corresponding input with the literal second
projection of the answer. This expression is fixed at every column.
No uniform recovery of a representation is needed.

One can even allow **eventual** repetition at the other column.
Its first projection repeats eventually, so injectivity of F there
cancels the initial segment. No injectivity of the product is claimed.

Now apply 2 to the second projections of a proposed menu. Any
extra fixed hit must have **unnamed** first projection for large k.
The same proof allows the procedure to choose j along with its list.
An unrestricted hit is easy by pairing the third explicit answer
from 1 with d.
For the oracle lower bound, given e find a completed correct menu
at k ≥ e by dovetailing the promised partial oracle procedure.
Simulate e through the maximum code of the second projections.
Later halting would make every fixed second projection d, contrary
to the transferable extra hit. This argument requires correctness
on every completed menu, not a way to recognize successful guesses.

## Infinitely many ordinary choices do transfer

Here it matters that the choices are fixed-point combinators on the
**product**. A pair of combinators applied to the two factors would
only prove the weaker assertion about transfer.

Use [Open clocks §§1,3,5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/open-clocks.md#3-every-fixed-answer-excludes-all-sufficiently-long-delays)
with H = λx z.J_{r z}(x (σ z)), σ z = λb c.c z, and c₀ closed
with σ c₀ = c₀. Take literal G = λx s.s (F(x L)) (λz.J_{r z}(x R (σ z))),
inlining J. In particular x R (σ z) is normal under the binders.
For h ≥ 0 let Iʰ denote h separate identity arguments and put

    Nₕ = λs₁ … sₕ u g.g (u Iʰ u g),       Yₕ = λg.Nₕ Iʰ Nₕ g,
    Zₕ(G′,t) = Nₕ Iʰ Nₕ G′ R t.

Yₕ satisfies the open fixed-point law by head reduction. For any
reduct G′ of G and t = c₀, Zₕ(G′,t) equals y = (Yₕ G) R c₀.
This y is fixed by x ↦ J_{r c₀}(x).

Use the directed cost D(u,v) of a join, charging parallel rounds
only on u. Fix a representative y of a class that occurs. Let V consist of
y and all literal projections (r c₀)ⱼ Kᵢ equal to y for i = 0,1,
in the notation of Open clocks. At this particular k the event
program has finitely many announcements, each giving a finite block.
Every other cell projects to Ω, whereas y has a binder. Thus V is
finite even though no last activation time is given.
Put b = max over v in V of D(v,J_{r c₀}(y)).

If this class occurs at h, minimize p = D(Zₕ(G′,t),v) over the
indicated G′,t and v in V. Append the comparison to J_{r c₀}(y),
at total cost at most p+b. The first h+1 spine contractions through
the supply of u cost separate rounds since Nₕ is normal and each
creates the next redex. They are forced by the binder on the right.
At the cut, the remaining g binder has unchanged body
g (Nₕ Iʰ Nₕ g), and its operand is some further reduct of G′.

Every reduct of G has shape λx s.s U V′, since s is a variable.
Leave U untouched. Suppose the original second component reached
V′ in m parallel rounds under the binders. Starting again from that
**original** component take m cofinal waves of Open clocks §1.
Each extends full development of the preceding forest. Complete
the old stages and terminal tails, visiting children first, and
develop old data. The five-step front moves the selected wrapper
once into its child. A three-step back adds a child without changing
old wrappers. A tail application cannot fire across its stage.
Thus by induction the selected wrapper still contains x R (σ z),
which is normal. Work under fresh names so the local wrapper binder
cannot capture x,z. By monotonicity and the parallel triangle V′
reduces to this very forest. We need no claim about where the
wrapper was in an intermediate pending binder on the path to V′.

Use just this continuation to obtain G″. Supply G″, project with
R (erasing the first component) and supply the current reduct t′
of t. Substitution changes only forest data. The distinguished
payload becomes **Zₕ(G″,σ t′)**. These advances are free on the
charged side by the parallel rectangle.

The finished-forest comparison of Open clocks §1 now gives that
payload against y or a literal right projection at cost at most
p+b−h−1. It belongs to the same class y since σ t′ =β c₀. The
right comparison starts at J_{r c₀}(y), so a printed target is
literally (r c₀)ⱼ Kᵢ. No change of index on the charged side is
needed. Hence the right target belongs to V, forcing h+1 ≤ b by
minimality.
Each class occurs only finitely often. This proves infinitude already
after the two applications to R and c₀, hence also at G.

Finally the halting set decides β equality on codes. Test the Yₕ
outputs against both names until an extra one is found. This supplies
the stated upper bound. The same construction works for any fixed
finite number of distinct supplied answers ≥ 2 using the last
paragraph of Fixed portfolios §4.

**Independent check for ordinary choices alone.** This consequence
also works using the one operator C from
[Closed choices §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b08bfbde2334224e79b87c21e244a2daa94c33f5/notes/closed-choices.md#1-which-programs-agree)
in place of the Fⱼ. Name Θ C and one missed fixed answer. For any
Y fixed-point combinator, the map

    f ↦ (Y (λx.⟨f(x L), H(x R)⟩)) L

is itself a fixed-point choice at all closed f, by projection of
the fixedness equation. At C it must equal Θ C. Thus every extra
answer of this form requires a second projection different from d.
The same cost proof gives infinitely many such classes and the
same lower bound applies. This version needs no comparison between
different columns.

The script checks finite parallel prefixes, premature work under
the product and allowed projection patterns. It does not test
unbounded costs, the two cited constructions or general β inequality.
