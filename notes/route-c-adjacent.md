# The first merger in prescribed waves

21 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7897231738) · [Test](../experiments/route-c/adjacent.py) · [Question](../research/problem.md).

**Ordinary argument in λβ.** For the [one-list candidate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#1-a-tag-with-a-known-origin),
at the first wave where S catches P, each opposing front count
can be chosen to differ by at most one from its target count.
This gives a minimum formula with just **one** raw-to-protected
test per alternative. All other tests concern spellings already
known to equal S. They may need further exchanges at later addresses.

The [finite-fibre result](route-c-fibres.md) leaves the cheapest
comparison open. Here we minimize the number of **prescribed waves**
on P. A wave can contain many ordinary parallel rounds. This cost
need not be the least number of parallel rounds.

## Which finite target?

Use the normal generators f,g, raw prints, protected P and default S
of the link. Both open to a literal field B on themselves. In a
finished field count nodes in the ordered tree of wrappers. A front
moves the old input to a new first child and replaces it with a
front print. A back appends a child with a back print. The starting
stage at address j has one input and no children. Denote the raw
front and back with **normalized** numeral by Fⱼ and Gⱼ. Write
fⱼ and gⱼ for the same prints with the literal iterated successor
before normalization. These lower-case terms can reach their
upper-case counterparts. Every print is β-equal to S, by the
fixedness proofs and opposite expansions, independently of P =β S.

Put W₀ = P. Open P once to B[P]. For Wₙ₊₁ use this field after n
exterior waves, with Wₙ in the old wrapper. A wave advances every
pre-existing front and terminal by one block. Normalize new exterior
indices, use normalized numerals at birth and leave newborn payloads
alone. Give each pre-existing printed payload one full parallel
development Δ. The old P uses its prescribed opening at the bottom
instead. Each Wₙ →* Wₙ₊₁ extends a full development, including the
sole redex D D at the bottom. Hence P =β S iff S →* Wₖ for some k
by confluence and the parallel triangle. Let m(Y) be the first k
with Y →* Wₖ, or ∞. These hits persist at every later k.

## Removing wide gaps

In a subtree at j after t waves allow any incoming target following
a prescribed sequence X₀ →* X₁ →* …, currently starting at X₀.
It ends at Xₜ. For a print this can be the Δ sequence starting
at any age. For the original P use the W sequence. The other arm
starts with an input Y and the unnormalized index at j. It has to
reach that exact target. Write C(j,t,X,Y) for this possibility.

At zero waves the test is Y →* X₀. At positive t, the target has
2t children. Number the root 0. Before work inside children, the
incoming tokens, their final ages and the number of waves available
inside the corresponding child are as follows.

| Position | Token | Final age | Child waves |
| --- | --- | --- | --- |
| 0 | Fⱼ | 0 | none |
| 1 ≤ s < t | Fⱼ | s | s−1 |
| t | X | t | t−1 |
| t < s ≤ 2t | Gⱼ | 2t−s | 2t−s |

Indeed a front print spends one wave at its parent before moving
down. A back print starts in its own child. For a child subtract
its wave count from the final age to obtain its starting age.

A source with c fronts has the row fⱼ repeated c times, Y once,
then gⱼ repeated 2t−c times. Use the [finished reading](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#1-the-list-and-the-new-terminal)
and [birth factorization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/return-across-prints.md#why-the-raw-source-is-well-defined).
In particular, keep indices unnormalized on the source when
producing children, performing any index work in each separate
copy afterwards. A finished six-argument stop cannot be a partial
front. A child applied to a tail cannot consume that tail. Thus
each child is an independent comparison of the indicated kind.
Conversely any such row and child matches give literal reductions.

Suppose c > t works. Change it to t+1. At position t the same fⱼ
still opposes X. At t+1 the input Y must match the back child
after t−1 waves. It could already match that same initial child
after 2t−c waves, so just advance the target. All other positions
can use identical print types and identical expansion counts.
If c < t change it to t−1. Now gⱼ still opposes X. For c ≥ 1
the front child at c advances to the front child at t−1. For c = 0
we had Y →* Fⱼ, so we can also supply ΔFⱼ as input to the larger
child when t ≥ 2. At t = 1 keep the root match. Repeat by induction
on t. This can change the source route. It preserves the exact
target, even its off-path payloads.

## The minimum

Fix n and start with Y = S at level zero. For j from 0 to n−1 put
t = n−j. Follow only the child containing the target old P.
Keep a set of possible source inputs. For each current Y retain Y
and also allow the following replacements.

* Insert fⱼ if C(j+1,t−1,(Δⁱ Gⱼ)ᵢ,Y) holds.
* Insert gⱼ if Y →* Fⱼ at t = 1, or if
  C(j+1,t−2,(Δⁱ⁺¹ Fⱼ)ᵢ,Y) holds at t ≥ 2.

These are exactly the three neighboring counts. The independent
tests never consult the protected old input. The same recurrence
computes each C by following its incoming target sequence and
testing the remaining source candidates against its last term.
For fixed n this is a finite Boolean combination of **positive**
reduction tests. It need not decide negative reachability.

For either raw occurrence R = fⱼ or gⱼ let e(R) be the first n
where it can be inserted. This persists for larger n. Each auxiliary
target extends by reduction as n increases, including the transition
from the bare Fⱼ to ΔFⱼ in its new child. Moreover, writing R′ for
the normalized **opposite** print and d for the [directed distance](route-c-modulus.md),

    j+1 ≤ e(R) ≤ j+1+d(R′,S).

Indeed keep S up to j and use S →* Δᵈ R′, matching all remaining
exterior counts. The distance is finite. Any searched join gives
a computable upper bound. The upper bound can be strict.

The exact minimum is

    m(S) = 1 + min over R of max(e(R), m(R)).                         (1)

S cannot reach P before its first binder, since its last I cannot
give the normal Q. For S →* Wₙ₊₁ factor at the binder through B[S].
With no replacement we would have S →* Wₙ, impossible at a first
hit. Otherwise the last replacement R has e(R) ≤ n and R →* Wₙ.
Conversely at any n meeting these bounds insert R and keep it
through all later levels. This proves (1), including infinity.
At a minimum n+1, any winning R with j+1+d(R′,S) < n must therefore
have m(R) = n. Only later or expensive opposite prints can allow
a strictly earlier raw hit at that minimum.

## Why the opposite test cannot just be a direct hit

Here is a control for the normal list geometry. Use two address
states K = λx y.x and K′ = λx y.y, starting at K with constant
successor K′. Take I = λz.z, L = λz.z I, C = λz.I, and print
t L C I in front and t I I in back. These are normal open templates.
Put X = I I L I, Y = K′ I I and use Δⁱ X for the incoming target.

The first match takes two waves. Only f₀ can supply Δ² X = L I
among Y and the four source prints. Hence use three fronts against
two. But Y cannot give ΔG₀ = C I directly. In child 3 use two
fronts against one. Then f₁ gives C I, and Y is literally G₁.
All other positions match by equal counts. Here e(f₀) = 2 while the direct bound is 3. The test exhausts the
six finite β cones and checks all nine positions of the literal
field. It also compares all cuts against the recurrence on monotone
hit tables, exhausting the two-wave cases by branching on queried
thresholds and sampling through eight waves.

This control uses a different address program and ordinary inputs.
It does not assert a merger for the tagged candidate. Equation (1)
isolates the remaining question there. Can a raw print ever supply Wₙ
at a first hit, even with all the permitted deeper exchanges?

## Removing the opposite tests for the merger question

Change only the comparison targets. Keep the actual terms, approvals
and reductions of the problem. At birth immediately advance each
normalized print to a chosen common reduct with S. This is effective
by dovetailing, since the [positive link argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#1-a-tag-with-a-known-origin)
already proves equality with S. Choose once per side and address.
Thereafter give this payload one full development per wave. Call
the new targets Tₙ and their first-hit function v. Each new wave
still extends a full development, so a merger is equivalent to
v(S) < ∞. The cost v can differ from m.

Now e(R) = j+1 exactly. At every admissible level keep S until
that level, insert R and use S to supply the opposite target.
No later exchange is needed. This works even when the opposite
position is the root. Conversely a source token opposed to the
old P must be original or born at j < n in the n-wave field.

**Cancellation below the first merger.** For any input U and
0 ≤ k < v(S),

    B[U] →* Tₖ    iff    k ≥ 1 and U →* Tₖ₋₁.                          (2)

At zero the binder excludes P. Otherwise read the field against
its k−1 waves. A replacement on the target old path leaves a last
print R at j < k−1 with R →* Tₖ₋₁. Insert that very print directly
from B[S] at the same level as above. This gives S →* Tₖ, impossible.
Without replacement we obtain the asserted reduction of U. In
reverse just use the prescribed exterior. The argument does not
require U fixed or even closed.

Write Zⱼ for the actual bottom M(t) I on either side at address j
with unnormalized index. For the ten literal layers this gives

    v(S) = 1 + min over both sides and j of max(j+1, 10 + v(Zⱼ)).      (3)

Indeed a first hit at n+1 gives a last replacement B¹⁰[Zⱼ] reaching
Tₙ with j < n. Apply (2) ten times. Conversely keep the original
input in each of the ten layers and insert the raw directly from S.
Missing minima give infinity. Thus a first hit can be chosen with
one exchange in the outer field and **none on the old path through
the ten layers**, with the entire prescribed exterior still required.

More generally, suppose a given Zⱼ reaches Bᴺ[x] in c parallel
rounds. For a winning j in (3), if c ≤ 10 then
Bᴺ[x] →* Tₙ₋₁₀₊c by the triangle. If c > 10 the target may cross the
threshold, so (2) cannot simply be repeated. The unresolved part
of (3) is the actual decoder hit. In particular this argument does
not license replacing Zⱼ by its decoded result for free.
