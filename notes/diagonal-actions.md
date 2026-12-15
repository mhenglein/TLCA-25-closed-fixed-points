# What a diagonal reset can preserve

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752463420) · [Erasure](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752547865) · [Common square](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752608214) · [Cost](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752649533) · [Review](../reviews/diagonal-actions.md)

Can one produce the [two factors](switching-rows.md#1-preserving-everything-on-one-product) of a candidate operator as rows of one closed program by passing the previous parameter to the next action? The natural **open** condition kills every nontrivial return. A weaker condition works and preserves all periods. Even the resulting common square and the closed diagonal equations allow infinitely many cycles of every least period. We give a necessary cost test for a second answer and extend the cost argument separately to arbitrary operators with a collision.

All terms are finite, with β alone. A zero has no abstraction reduct. Write Ω = (λx.x x)(λx.x x). Use composition for products of maps, the last letter acting first. A term drops a free name if it has a reduct without that name. Otherwise it needs it. Both conditions are stable under conversion by confluence. No normalization assumption is made.

## 1. Passing the parameter

Let E be a closed ternary term and a closed. Assume only

    E(s,s,x) = a,                 E(t,s,a) = a                            (1)

for closed inputs. Write E(t,s) for its action on the third slot. Put

    Z_s x = λt.E(t,s,x s),       κ_s = λt.E(t,s,a).

Then Z_s² x = κ_s on all closed inputs by applying the inner abstraction at s. Every κ_s gives a at every closed argument. The condition for a common square is exactly equality of E(t,s,a) for all closed s, with t **free**. This follows by application to a fresh variable in one direction and abstraction in the other. It does not require E(t,s,a) = a openly.

For a nonempty word s₁,…,sₘ put L x = x sₘ. Its product is U L, with

    U y = λt.(E(t,s₁) ∘ E(s₁,s₂) ∘ … ∘ E(sₘ₋₁,sₘ))(y).

Thus L U is the cyclic product of the m actions, starting on the left with E(sₘ,s₁). Evaluation L is a bijection on the periodic classes from U L to L U, intertwining the actions. On a return at d the inverse is U after d−1 steps of L U, by associativity. Two such choices agree by injectivity at any common multiple. This preserves all least periods and gives closed transfers at each fixed d. For m = 1 use U y = λt.E(t,s₁,y), so L U is constant a. This calculation has no restriction on what periodic terms look like.

### The open anchor makes the product trivial

If E(t,r,a) drops t for every closed r, then **every two** of the actions in (1) compose to the constant a. Indeed

    E(t,r,E(Ω,Ω,Ω))

drops t. Mark the three displayed copies of Ω separately. In a reduction losing t, no mark can supply a binder in a redex crossing its boundary. Skip all internal steps and keep the three positions as separate variables through copying and deletion. Thus E(t,r,E(u,v,x)) drops t already with u,v,x free. Specialize those variables to closed terms and use t = r to identify the result with a. In particular Z_r Z_v x = λt.a for all closed r,v,x. The same proof uses arbitrary closed zeros for marked positions whenever the starting erasure is known.

## 2. A closed anchor can behave in both ways

Take the literal [family J](switching-rows.md#2-one-family-on-all-modes) with common square of value k and set a = k. Use Church pairs and write p(t) = ⟨t,t⟩. Compare

    E₁(t,s,x) = J(p(t),J(⟨s,t⟩,x)),
    E₂(t,s,x) = J(p(t),J(p(s),J(Ω,x))).

Both satisfy (1) by the square and fixation of k. In the second construction the extra Ω row separates successive blocks.

* For E₁ all κ_s are **pairwise different** on distinct closed classes. In fact Z_s x = Z_r y iff s = r and x s = y r.
* For E₂ all κ_s are the single κ = λt.J(p(t),k). This differs from λt.k although the two agree on every closed argument.

For verification apply the abstractions to fresh t. In [the first-leaf comparison](switching-rows.md#what-a-join-supplies) the input pair with mode p(t) cannot hit a closed listed end. The mode still contains t in every reduct by its rigid pair shape. The same applies to mode ⟨s,t⟩. The comparison works on open inputs, since its weak head steps treat the payload as an argument and all list ends are closed. Thus in the first case equality peels both layers directly, recovering s and the last input. In the second case the inner closed rows at k give k. Comparing J(p(t),k) with k would require its input pair to hit a closed end or Ω, impossible. In particular the variable survives although all closed applications agree.

For any distinct b,c the product Z_b Z_c has **disjoint cycles of every least length d**, with a closed injection of all labels for each d. Indeed the projected words of J modes are respectively

    p(c), ⟨b,c⟩, p(b), ⟨c,b⟩
    p(c), p(b), Ω, p(b), p(c), Ω.

Every cyclic adjacency consists of different modes, since Ω is a zero and pairs reach binders. Apply [the external word theorem](switching-rows.md#products-and-the-remaining-question) and the inverse from §1. At d = 1 every computable β-invariant classifier total on promised fixed inputs is constant on the resulting injection by [waiting](marked-answers.md#2-what-a-classifier-can-see). The obstruction in §1 therefore uses a genuinely stronger premise even for counting fixed classes.

## 3. Every zero mode leaves a trace

Now take **any** closed binary Z with Z_s² x = k for all closed s,x. Each Z_s fixes k by computing its cube two ways. If Z_t k drops a free t then every triple product is constant k. Use the marked expression Z_t(Z_Ω(Z_Ω Ω)) as in §1, then choose t equal to the next mode. More generally let H be a closed observer distinguishing some periodic class of a word from k. Then there are arbitrarily long words W and closed Y with H(W Y) ≠ H k, by taking multiples of the return.

For every list of n closed zeros rᵢ, every reduct of

    H(Z_{r₁} … Z_{rₙ} X)                                                  (2)

contains **disjoint reducts of the first n−2 mode occurrences** for every closed X. At X = k all n occurrences work. This refers to residuals of the indicated arguments, even for repeated identical modes. Use the actual binary applications throughout.

Indeed let P be any prefix of length i−1 of one of the witnessing words W with at least two letters remaining after its i-th letter. Then H(P(Z_t k)) needs t. Otherwise restore the three Ω copies in H(P(Z_t(Z_Ω(Z_Ω Ω)))) as before. Put the actual suffix after position i there. Choosing t to be letter i gives H(W Y), choosing the next letter gives H k. This contradicts erasure. If all copies descending from rᵢ in (2) disappeared, pull back through **all** the zeros. The result with independent modes drops the i-th variable. Fill earlier modes by P. At X = k the remaining closed suffix already gives k. In general choose two final modes equal to ensure that answer. This contradicts the preceding need. Disjointness follows by tracking the original mode positions, since a mark cannot consume an argument.

Taking b,c with F = Z_b Z_c and two periodic classes, the single map G = Z_Ω² is constant k on closed inputs, yet G(Fⁿ z) needs z for every n. Otherwise lift through the two zero modes and restore b,c, making Fⁿ⁺¹ openly constant. More generally this argument applies to arbitrarily many pairs and any H separating periodic points of F.

Let d(S,T) denote the least number of parallel rounds on the S side of a join, with no bound on the other side. Write D for one complete development. By [the triangle property](replication-rate.md#4-comparison-costs) d(S,T) ≤ b implies T →* Dᵇ(S). Hence (2) at price b requires at least n−2 nodes in Dᵇ(S), or n at k, even if the word applied is constant k on all closed inputs. One can instead sum lower bounds on the sizes of the individual zero reducts. There is no charge for a delay on the opposite path.

## 4. A bound without closed variation

Here F is arbitrary. Assume one [bare collision](replication-rate.md#1-calls-and-two-ways-to-use-the-input) for F. Finite fixed count suffices. Take its fixed center V, positive block size p, binary context M and uniform parallel costs a,c from that proof. Thus

    M(x,V) = Fᵖ x = M(V,x)                                               (3)

openly. Let H be any closed observer such that H(Fⁿ z) needs fresh z for every n ≥ 0. In particular H may separate two periodic solutions, but it can also be constant on all closed arguments. Fix a closed input X.

Use the [erasure order](erasing-observations.md#3-one-finite-image-suffices-for-the-a137-obstruction) P ≼ Q meaning that whenever C(P,u) drops u, C(Q,u) does too, for all binary contexts. Either of the following conditions suffices, with h ≥ 0.

1. For every k there is a closed Q in the image of Fᵏ with Fʰ X ≼ Q. This h may depend on X.
2. For every closed B, if B(Fᵏ z) drops z for some k it already does so at h.

Then for every S and b,

    d(S,H(Fⁿ X)) ≤ b    implies    n < h + p (1 + |D^(b+a)(S)|).          (4)

In particular this works **uniformly in X** if Fʰ is constant on all closed inputs, since that value is fixed. For example take F here to be G of §3 and H the identity. Lifting through all 2n zeros in Gⁿ z proves need at every positive n. If a fixed point has a finite tree with closed zero leaves and the fixed count is finite, [the tree bound](erasing-observations.md#2-a-bound-for-finitely-many-closed-divergent-positions) supplies condition 2.

**Proof.** For n ≥ h keep q = ⌊(n−h)/p⌋ outer blocks. Before one such block let K be H after j preceding layers and put P = F^(n−j−p) X. At least one of

    K(M(P,Fᵏ y)),            K(M(Fᵏ y,P))

needs y for every k with a single choice of side. Indeed otherwise take a common k by substitution. In case 1 the hypothesis also holds at P, since applying further powers preserves ≼ and the image of Fᵏ. Pass both losses to the same Q = Fᵏ t. In case 2 use k = h for both losses directly and write P = Fʰ t.

Consequently K(M(Fᵏ x,Fᵏ y)) has a closed representative on fixing either variable alone to t. By [open perpendicularity](erasing-observations.md#3-one-finite-image-suffices-for-the-a137-obstruction) it already has a closed representative at two free variables. Set y = V in (3). This drops x in H(F^(j+p+k) x), a contradiction.

Now the [live-group construction](replication-rate.md#2-one-group-per-block-at-a-uniform-price) applies unchanged to these q blocks. Use the chosen open join from (3) simultaneously in each block, costing at most a from H(Fⁿ X). Erasing the entire group of marked calls from any block would give the excluded loss on that side at a sufficiently large cut. The groups are disjoint and their descendants remain live. After m doubling stages costing mc there are q·2ᵐ such groups. The parallel rectangle therefore puts at least that many disjoint sites in D^(b+a+mc)(S). Take m = 0 to obtain (4). When n < h the bound holds directly.

If (4) fails for all p,a at applicable h, the two selected tags cannot collide. The closed family of tagged solutions then supplies two distinct fixed classes inseparable on the fixed promise, by the same waiting argument as §2. Conversely a finite list gives a classifier by search. Neither a large unbounded cost nor agreement at every closed argument forces another fixed class. Can the finite list force **bounded** comparison prices at unbounded n for some admissible H,X, or can one realize such a list despite the open dependence? [Q001](../research/questions/Q001.md) is open.
