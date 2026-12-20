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

With just (66) at G = λz.Hᵉ z we have (R), so periodic Lₐ(Θ Lₚ)
requires periodic Θ Lₚ. We used the other probe to rule that out.
A different one-sided L remains open, as does transfer back to the
original F.

[Local controls](../experiments/route-c/rooted.py) compare erasure with
projection and test the bounds on finite parts of injective orbits.
They do not certify the forest or replay proof.
