# Can the two outputs at one history entry reach a fixed point?

20 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7887055289)
· [Tests (65) and (66)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/universal-dec20.md#191-just-two-equalities)

**Neither can, for the two collision axes on a lift preserving the whole
periodic action.** Two evaluations at a zero and one return suffice.
This includes auxiliary solutions with no predecessor. Ordinary argument
in pure β. The count problem remains open.

## Three closed tests

For arbitrary closed F take the [pair lift](route-c-predecessor.md#restricting-the-list)
H x = ⟨F(π₁ x), J x⟩ with one change. Print **only** H-periodic pairs
with equal π₁ on finite proofs. For invalid trials print b₀,b₀ with b₀ the
[literal seed](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/joint-seeds.md#1-two-kinds-of-marked-terms)
for H at tag I. From the proposed printer index write H then b₀ before
checking the trial. Returning this syntax never runs b₀. Numerical
self-reference supplies the index, and H b₀ = b₀ for every installed H.

Printed pairs have equal H images by the list links. Iterate to a common
positive return to see they already agree. Thus the list kernel gives
injective J and H. Projection intertwines H and F and is one-to-one on
periodic points by the same links. Every Fʳ u = u with r positive lifts
to ⟨u,v⟩ with v fixed by t ↦ π₂(Hʳ ⟨u,t⟩). In particular the fixed count
is unchanged.

Take b to be the seed at **any** closed normal tag A.
Put Ω = (λx.x x)(λx.x x). Suppose a closed binary T satisfies

    T(b,Ω) = Hᵉ Ω,      T(Ω,b) = Hᵈ Ω,      T(b,b) = b,       d,e ≥ 1.

Write Iₖ = im Hᵏ. There exist m,n ≥ 1 such that for **any** nonperiodic
p, periodic a and **every** y = T(p,y),

    T(p,a) is nonperiodic,
    y ∉ I_N,       T(a,y) ∉ I_(N+e),       N = max(m,d+n,e).

For p ∈ Iₙ the last two exclusions sharpen to Iₑ and I_(2e).
All three values stay nonperiodic after any forward steps by injectivity.

## One probe at a time

A path goes through a pair's right field into one wrapper of its
[finished forest](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/cross-readings.md#2-reading-a-finite-forest)
and repeats from its payload. Allow arbitrary left fields and open
payloads under fresh local binders. From Hᵏ u a path of length k ends
at u or a periodic point up to β. Indeed join at the outer pair and
complete the right forest. Each old wrapper persists, and on the literal
side each payload comes from the old child or a print. Repeat in that
child. At a periodic point the old child is periodic by cancellation,
and every print is periodic.

Join the first test, completing the e right forests along the target's
old route. Continue the T reduction to this endpoint. The terminal is
literally Ω since its only step returns Ω. Mark the supplied Ω and
just Z in the supplied b. Constants in T are unmarked. In seed notation

    Z = V V,     V = λv p f.f (v v A R Q),     b = Z A R Q,
    R t Q = H t openly,      I = λx.x,

with V,R,Q normal. At a marked Z unfolding retire its mark and mark
only the new Z one generation later, starting at zero. Choose n larger
than every generation on this finite path. Replace each marked Ω by Y
and each marked generation g by λp f.f (H^(n−g−1) X).

The changed endpoint equals T(Hⁿ X,Y) openly by induction on the path.
Marks are disjoint closed applications. A step inside Ω does nothing.
The only step of Z is unfolding to λp f.f b. The replacement before
unfolding equals the changed contractum by the open R t Q law applied
to the changed successor. At every other redex the contracted binder
is outside marks since no mark is a binder. Substitution carries marks
whole with any number of copies, including zero. It commutes with
replacement after freshening binders away from X,Y.

Neither mark changes the completed structure. Binders cannot be marks,
required spines outside data use a local variable head or contain the
local receiver free, and generators and indices are normal. Marks may
change left fields and other payloads. The terminal Ω has no proper
redex and differs from Z. If unmarked it would persist at X = Y = b,
giving a path from b to Ω. This is impossible since Ω has no abstraction
reduct. Hence it is marked and the same path now ends at Y.

For x ∈ Iₙ supply an n-step predecessor at X. Supply any nonperiodic z
at Y. If T(x,z) = Hᵉ u, path comparison forces u = z. Transpose for m.

    x ∈ Iₙ, z nonperiodic   ⇒   T(x,z) ∉ Iₑ or T(x,z) = Hᵉ z,       (R)
    x ∈ Iₘ, z nonperiodic   ⇒   T(z,x) ∉ I_d or T(z,x) = Hᵈ z.       (L)

Either line forces nonperiodicity. The exposed pair in (R) exists
for every z. No two paths need to remain distinct after substitution.

## Apply both tests at the same p

Use (L) at T(p,a). If y belonged to I_N, (L) at T(p,y) would give
y = Hᵈ p. Thus y is nonperiodic and cancellation gives p ∈ Iₙ.
Now (R) at that same T(p,y) gives y = Hᵉ y, impossible.
So y ∉ I_N. By (R), T(a,y) in I_(N+e) would force y ∈ I_N.
If p already belongs to Iₙ, apply (R) to this nonperiodic y directly.
It cannot belong to Iₑ, and cancellation excludes T(a,y) from I_(2e).

**Previous lift.** Keep the two extra inert prints Ω and Ω I and use
the probe Ω Ω in both tests. Its only steps are self-steps, and no
proper subterm is the whole probe or Z. Paths from periodic points
can now also end at the two inert prints but never at Ω Ω. Require z
distinct from both prints in (R) and (L). Every nonperiodic complete
history entry p qualifies since it is a pair. Then y is also a pair
by the exposed path at T(p,y), independently of periodicity. Hence
the sharper bounds apply to these histories on that lift too.

## Scope for (65)

Under finite nontrivial count two different normal tags give equal
seeds as answers b. The [collision axes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a756a0138cbd2d80f1b3b5ed591b8234f95448aa/notes/paired-inputs.md#1-keeping-the-input-free)
supply both tests for some d = e at that b. The
[protected histories](route-c-inert.md#choosing-the-history-without-assuming-a-finite-count)
exist since the orbit of Ω has no repetition. Set L = T and take
y = Θ Lₚ. Neither Lₚ a nor Lₐ(Θ Lₚ) can reach a fixed point.
This closes the shallow case left in the previous note.
The separate middle test Lₐ(Θ G) equals a if Θ G = b and Lₐ b = a.
We draw no such conclusion if Θ G is another periodic point.

**Correction to cb8068d.** The open equation L(b,z) = Hᵉ z and
L(a,b) = a already suffice by [the single open test](route-c-transmission.md).
This includes the operator identity in (66). The score proof there
uses no special diagonal prints. For a normal tag use the Z replay
above with X = a. The question left here concerned just closed
evaluations. For these the following change also gives a test for
new solutions on the original F.

[Local controls](../experiments/route-c/rooted.py) compare erasure with
projection and test the bounds on finite parts of injective orbits.
They do not certify the forest or replay proof.

## One closed probe that would produce new F solutions

Make **one more lift**, writing H for this version only. Print pairs
with equal first projections certified **fixed** by H. Keep the
diagonal b₀,b₀ as fallback. The construction above works with r = 1.
Thus H is injective and π₁ bijects the fixed sets of H and F. We give
up control over the number of lifts of proper cycles. From a fixed point
every path now ends at a fixed point, even off the old route.

Choose tagged b and another fixed a. Write A = π₁ a and B = π₁ b,
so A ≠ B. A sufficient test for a closed y to be fixed is

    T(b,Ω) = Hᵉ Ω,          T(a,y) = a,          e ≥ 1.              (P)

Replay the first equation as above. For clarity, at each exterior
redex (λv.M) N replace whole marks by holes in the syntax tree.
Neither its application nor its binder is a hole, so the redex is still
present. Filling holes after substituting N for v agrees with first
filling M,N then substituting, by induction down M with fresh binders.
The hole case uses that the filling has no free v. This includes
duplication and erasure. Only the separate internal Ω and Z steps need
the special rules above.

In the erasure case use X = a, Y = y instead of two copies of b.
This gives a path from a to Ω, impossible. With the terminal marked
the same substitution gives a path from a to y. This is a path through
**fields**, not β-reduction of a to y. Hence H y = y, so F(π₁ y) = π₁ y.
The deep result used here is T(a,y) = a itself. Neither T(b,b) = b
nor a second probe is needed. Periodic prints would give only periodicity.

### Separating results on the original operator

Give any finite list D of distinct F-fixed classes including A and B.
There are computable H-history columns p(j,i), H p(j,i+1) = p(j,i).
Call a column successful if at **some** entry p it admits (P) and two
closed programs U,V with

    U(b) ∈ D ∖ {A},         V(a) = A,         U(p) = V(p) = π₁ y.     (C)

Use positive equality to a designated list member for membership.
Allow all witnesses to vary with the entry.

* Every success gives an F-fixed class outside D.
* Different columns give different results. Infinitely many successful
  columns suffice for infinitely many F-fixed classes. With a finite
  exhaustive D **no column can succeed**.

At stage s check bounded β proofs on the actual column texts at levels
i ≤ s, scheduling all codes and bounds fairly. Outside a first hit every
slot returns H applied to the next slot without evaluating it. Use the
[syntax recursion construction](route-c-inert.md#choosing-the-history-without-assuming-a-finite-count)
with an extra numerical column argument. A hit gives one common
instruction for the stage. Only syntax is needed to check proofs.

1. If a success has output certified equal to A, return b in its
   column. If certified equal to another member of D, return a there.
2. If two different columns have certified successes with equal outputs,
   return a in the first column and b in the second.
3. On a certified positive period of an entry return Ω in that column.
   Cancellation would make Ω periodic, impossible.

Use a fixed priority on ties and b on unmentioned columns at a hit.
Suppose a first hit actually occurs. At every cited level a column
given a or b now equals that anchor by the preceding instructions
and fixedness. No program text changes. All checked proofs still
hold on their exact terms. Thus p = a implies π₁ y = V(p) = V(a) = A,
and p = b implies π₁ y = U(p) = U(b) ≠ A. These contradict the
respective hits even when U,V,y themselves contain column texts.
Hence all instructions continue. Both claims follow by fairness and
(P). Successful columns can be enumerated by positive proofs alone.

### Consequence at the same history index

For any closed fixed point choice Θ take G = L b and y = Θ(L p).
Suppose

    L(b,Ω) = Hᵉ Ω,          L(a,y) = a,          Θ G = b.

Use T = L, U(t) = π₁(Θ(L t)), V(t) = π₁(L(t,y)). Then (C) holds
by the auxiliary fixed point equation. The first test L(p,a) = a
in (65) is unnecessary. Even Θ G = b can be weakened to
π₁(Θ G) ∈ D ∖ {A}.

Under finite exhaustion suppose just the Ω test and **both**
L(a,Θ G) = a and L(a,Θ(L p)) = a. By (P) the middle argument Θ G
is H-fixed. Its projection is listed. The preceding exclusion forces
that projection to equal A, hence Θ G = a. Thus a choice different
from a cannot give both returns. This holds for all tests at every
entry without requiring an open equation or even all closed instances.

The missing step is to produce (P) and (C) on infinitely many columns
from two arbitrary fixed points. The probe supplies fixedness, but it
does not construct the interpolation at p. The local controls check
the two print policies on permutations and the role of independent
column replies.
