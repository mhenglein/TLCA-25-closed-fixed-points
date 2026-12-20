# One history family for all finite sequences of directed steps

Ordinary proof sketch for [#152](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152).
Work in closed pure λβ. Fix F with two distinct fixed classes a,b, with b the
[fixed point built using a normal tag](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b859b8c509532e1403f58844def88d9f50e1f25f/notes/joint-seeds.md#1-two-kinds-of-marked-terms).
We may always pick this b first. This removes the finite horizon of
[§26.3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b859b8c509532e1403f58844def88d9f50e1f25f/notes/universal-dec20.md#263-an-exact-test-on-histories-up-to-any-given-bound)
at this default. No finite count is needed for necessity.

## Claim

There is one computable family hᵢ(u) of closed texts on names of closed β-classes,
respecting β in u, with hᵢ(u) = F(hᵢ₊₁(u)). Add a separate symbol 0 with hᵢ(0) = b.
Take any finite word R₁,…,Rₖ of reflexive directed relations on the symbols.
Write u ⇝ v for a path taking these steps in order. For each step allow the
reflexive compatible closure of all hᵢ(x) → hᵢ(y) with x Rⱼ y. Thus one
program acts on a finite list of sources and then on the corresponding targets.
Each generator has a common level at its two ends. Different generators may
use different levels. Between steps use β equality.

An ambient path from hᵢ(u) to hⱼ(v) requires

    u ⇝ v   or   (u ⇝ 0 and 0 ⇝ v).                                  (1)

For i = j this is sufficient if M(z,b) = M(b,z) = Fᵈ z on closed z.
Follow the direct path, or apply M to the two paths in parallel d levels
deeper. This includes finite exhaustion by the
[collision axes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b859b8c509532e1403f58844def88d9f50e1f25f/notes/universal-dec20.md#174-expressions-from-a-collision)
(vary the tag over closed terms, whose finite β-invariant c.e. partition
must be constant by the waiting argument). For a repeated symmetric graph
the exact same-level distance then is min(d(u,v), max(d(u,0), d(0,v))).
Zero steps mean equality. We do not claim sufficiency at unequal levels.

## The seed calculation

Use [clean waits and lifting](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b859b8c509532e1403f58844def88d9f50e1f25f/notes/joint-seeds.md#1-two-kinds-of-marked-terms)
throughout. Searches on their own finite texts may prescribe replies on a first
positive certificate. With no hit each wait is a zero with cofinal stages
containing neither a proper closed zero nor the seed Z. When different indices
must be inequivalent, race a proof of their equality with distinct numeral
replies. Only finite β proofs, including proofs at free variables, are tested.

We need one extension of that lift. Suppose P(w,b) = G(b), for a permanent
clean wait w. For independently large enough m,r, we have **one** compatible
step

    P(X,Fᵐ U) → G(Fʳ V)

on X → w and all pairs from {b,Fⁱ U | 0 ≤ i < m} to {b,Fʲ V | 0 ≤ j < r}.
Here each set includes b. The witnessing program is closed and the two
evaluation equations hold openly in X,U,V.

Indeed join the readings, marking w and both designated seeds. In the notation
of the reference, b = Z I R Q and Z = V₀ V₀ with V₀ = λv p f.f (v v I R Q)
normal. Mark only the literal Z. Its only own step gives λp f.f b.
**Retire the old mark** and mark just the successor Z inside b. Thus the
unfolded frame contains a descendant but is never itself a marked position.
Copy or erase marks in exterior substitutions. Advance the outer surviving
waits to clean stages on the common term, continuing both histories.
A literal Z cannot contain a wait or another Z since its proper subterms
are normal. A wait cannot coincide with Z, which reaches a binder.
Hence only two seed marks may overlap, and then exactly.

Here is the replay induction. Let H(z) = λp f.f z and take depths greater
than all generations used. Along the left path replace each marked wait
reduct by X and each marked literal Z of generation g by H(F^(m−1−g) U),
starting at g = 0. At every stage the result equals P(X,Fᵐ U) by β.
Initially use H(z) I R Q = F z openly. A step inside a wait disappears.
The only step within Z replaces it by H(Z I R Q) with the inner Z at g+1,
so the same open equation proves the induction step. After this contraction
only that inner Z carries the mark, even in a partially applied frame.
Every other contraction is exterior since no marked term is a binder.
Replacement commutes with its capture-free substitution, copying the same
generation to each copy or deleting it. Indeed each mark is closed and
binders are renamed away from the fresh variables before replacement.
The right path has the same induction with r,V and no wait substitution.

Cut out the union of residual positions in the common term. At a seed
position marked on just one side, the other side uses H(b) = Z. At a shared
position use one slot z under λp f.f z. Its left input is F^(m−1−g) U
and its right input F^(r−1−h) V. These may differ. Even b = F b allows
generations 1 and 0 to meet. This is why we use a step between two evaluations.
Insert H(z) at each seed hole and a variable at each wait hole, using fresh
variables per position. Abstract them all to get one closed program. For
waits use X on the left and w on the right, restoring each right residual
by reduction. Both evaluations now give the induction results, even with
unmarked occurrences elsewhere in either program.

## Blocking the two boundary segments

Write [D] for a single compatible step generated by D. For each k ≥ 1
we can compute p,t excluding, simultaneously for all closed A with A(a) = a,

    A(p) [t → b]^k [p → t] [b → t]^k b.                              (2)

Only one finite choice is needed. Take a compatible reflexive symmetric
relation T giving a,b distance three by
[Symmetric pins §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b859b8c509532e1403f58844def88d9f50e1f25f/notes/symmetric-pins.md#2-several-paths-at-once).
Fix a shortest path a—x—s—b. All F-iterates of s are within one of b and
within two of a, by compatibility. Thus any two are within two of each
other. The midpoint of a path of length two gives no strict bound here.

For k = 1 a witness takes the form

    E(t) = A(p),    E(b) = D(p),    D(t) = G(b),    G(t) = b.

Use p,t as joint waits searching for these equations, A(a) = a **and** the following
lifts. On permanent waiting the ordinary lift at D(p) = E(b) gives

    L(X,b) = D(X),    L(p,Y) = E(Fⁿ Y).

Now lift L(t,b) = G(b) by the seed calculation with r = n+m. Ask for its
open step certificate too. On a hit reply p = a, t = F^(n+m) s. Use
X = p and U = V = s. The step starts at L(p,Fᵐ s) = E(t) = a and ends at
G(t) = b. Every generator, including p → t, costs at most two in T.
The two-step relation is compatible by padding, a contradiction. So the
waits are permanent, when any witness would provide the searched lifts.

For larger k, let p′,s′ be the previously computed pair for ⌈k/2⌉.
Give p,t fresh joint waits. Pair off consecutive moves on each boundary, reading
the right boundary backwards. At each join E(b) = V(t) ask for the ordinary
lift L(X,b) = V(X), L(t,Y) = E(Fⁿ Y), with a common n for all pairs.
Larger depths work by precomposition. Search for (2), A(a) = a and these
certificates. Reply p = Fⁿ p′ and t = Fⁿ s′. On s′ → b use the program
z ↦ L(Fⁿ z,z). Its two values are

    L(Fⁿ s′,s′) = L(t,s′) = E(Fⁿ s′) = E(t),
    L(Fⁿ b,b) = L(b,b) = V(b).

The diagonal L(z,z) in the first draft missed the power on the first input.
An unpaired move W uses W ∘ Fⁿ on s′ → b, giving W(t) → W(b).
The middle program D uses D ∘ Fⁿ on p′ → s′, giving D(p) → D(t).
Scaling **both** replies is essential for the latter.
Now A ∘ Fⁿ still fixes a, contradicting the previous bound. This proves
the induction without having to decide that any earlier wait is permanent.

## From a bad path to (2)

Use the [merging schedule of §17.2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b859b8c509532e1403f58844def88d9f50e1f25f/notes/universal-dec20.md#L1514-L1527).
On numerical names and levels, each slot simulates a common schedule to
its level. At stage l merge names by the finite β proofs seen so far,
keeping earlier merges. Normally return F applied to the next slot at the
least current name, without evaluating it. Numerical self-reference supplies
the texts. Fairly test finite ambient paths with proofs using levels and names
at most l. Use only their actual generator lists with identities added, modulo
current merges. Test failure of (1) on this finite word. If necessary reverse
the path and take converses in reverse order. We then have

    u cannot reach v or 0.

At the first failure reply to each used nonzero group by its own clean
wait, with a joint search described below. Unused groups can return b.
Through stage l, each designated earlier slot at level i now equals F^(l−i)
of its group's reply. Absorb this common power on each generator in its
program. This is where equal levels per generator matter. Constants in programs
remain untouched. There is now an ambient path on waits and b.

Add a fresh nonzero symbol q with its own wait. Prepend the single arrow
q → u and append v → 0 (identity if v = 0), with identities everywhere.
Use the endpoint powers as programs on these steps. The new path goes
from A(w_q) to b with A(a) = a. Reset k to the original length plus two.
In this extended word of length k, q cannot
reach 0 and has no incoming nonidentity edge. Just reusing u could let 0
reach it, even in a single directed step.

For permanent distinct waits put S = all wᵢ → b with i ⇝ 0, P = all b → wⱼ
with 0 ⇝ j, and M = all wᵢ → wⱼ with i ⇝ j (wait indices nonzero).
The path implies one in

    [S]^k ; [M] ; [P]^k.

Indeed split each step into these three types, using its own edges. At a
meeting of wait targets and wait sources, the
[clean overlay rule](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b859b8c509532e1403f58844def88d9f50e1f25f/notes/selector-comparisons.md#2-combining-two-moves-at-waits)
fuses two steps into their union plus their ordered composites. A step on a
union splits in either order by changing the two sets of arguments separately.
Induct on prefixes. Slide the new S left over each old P, where any composite
is b → b. Slide it over the old M, adding only arrows reaching 0. Slide
the new M left over old P steps, extending their paths from 0. Fuse the
two M steps. All composites follow the time order and old edges can stutter.
No fusion uses b as the meeting index.

The joint waits search for **this last normalized certificate** and A(a) = a,
plus the separate distinctness test. On a normalized hit return the p,t of
(2), assigning p to q and t to every other wait. S becomes t → b, P becomes
b → t and the only nonidentity M possibility is p → t. This contradicts (2).
So they stay clean and distinct, when the original path would force the
certificate. This rules out the first failure. The two searches are nested.
Only equations in a winning certificate need to survive its replies.

Thus every slot continues. Merged names agree at all levels by unfolding,
and every genuine violation would have a finite witness still failing after
all true merges among its names. This proves (1). The separate finite
assignment tests of [§17.2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b859b8c509532e1403f58844def88d9f50e1f25f/notes/universal-dec20.md#L1514-L1527)
can run on the same schedule, replying by fixed classes at their own first
hit. In particular nondefault trajectories can avoid every fixed class under
finite exhaustion, since assignments to a and b separately would force any
fixed hit to equal both.

## Check and limit

[temporal.py](../experiments/route-c/temporal.py) checks the graph bookkeeping
on all words of length ≤ 2 on three symbols, including directed reversals and
both default routes, and checks the depth arithmetic separately. These finite
checks do not certify the reduction argument. The family is computable on
syntax. It gives no closed selector returning a new F-fixed class.
The remaining question is whether a fixed solution can be forced in a
separated component. TLCA 25 remains open.
