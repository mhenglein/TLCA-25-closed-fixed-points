# When a range can admit a return

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7857908991) · [Argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7857932888) · [Three tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7857965119) · [Powers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7858031649) · [Review and replay](../reviews/return-obstruction.md)

Use pure β on finite untyped λ-terms. All inputs, programs and fixed points are closed unless a free variable is specified. Include divergent terms. An image or fiber is taken on β-classes.

**The proposed retraction of [C016](../research/claims/C016.md) is impossible for every exact classifier.** In fact some list of length at most three fails the [A118 finite tests](finite-interpolation.md#1-result) even when the program is chosen after seeing the list. The same obstruction works on the first labels alone and on exposed pairs of labels. This closes these routes to a finite count above one. [Intrigila's original question](../research/problem.md) stays **open**.

For any closed unary injection P we get a characterization. Its image admits a retraction if and only if P has a closed left inverse. Even the following weaker requirement forces a left inverse, and hence countably infinitely many fixed classes of P by [C012](../research/claims/C012.md).

> For every two chosen members of the image and any one closed term w, some closed Q fixes those two members and takes w into the image.

The proof works for any finite positive arity and requires uniqueness only in certain fibers. Section 6 gives a further restriction on **arbitrary injective operators** with a hypothetical finite exhaustive fixed set. The reduction to injective operators preserves the count.

## 1. The obstruction at a single input

If A ≠ B there is a closed t such that no closed C satisfies

    C(A,t) = A,                      C(t,B) = B.                          (1)

This is the [two adjacent tests theorem](diagonal-chains.md#1-the-two-adjacent-tests). Here is a short proof. Suppose otherwise, also getting witnesses for B,A by reversing arguments. Let two waiting terms t,s search jointly for programs E,D with

    E(A,t) = A,    E(t,B) = B,    D(B,s) = B,    D(s,A) = A.

On success put U = E t, V = D s, and prescribe the replies t = V x, s = y using

    x = Y(λz.E(A,V z)),               y = Y(λz.U(D(B,z))),

with the same fixed point combinator Y throughout. The search succeeds by assumption. Unfolding gives x = A, y = B, hence s = B and t = V A = A. The two bodies under Y now agree by substitution of parameters. Consequently A = B, impossible.

**Quick exclusion of an ordinary C016 retraction.** Take n = 1 in C016. Suppose R retracts onto the data D there and choose distinct A,B in D. At d = R t the [two-sided identity of A062](open-labels.md#7-consequences-and-controls) supplies a closed operation m with m(X,d) = X = m(d,X) on D. Thus C(x,y) = m(R x,R y) contradicts (1). This particular invocation of A062 only needs its original two-label case. A different proof below treats all label counts and avoids assuming a common R or the slot implementation.

## 2. Presentations and clean inputs

Let P be a closed program with n ≥ 1 arguments. Write D for its image. A **clean zero** is a term with no abstraction reduct such that each reduct can be further reduced to one with no proper closed subterm lacking an abstraction reduct. For a tuple p = (p₁,…,pₙ) write P(p) with the arguments spliced. A coordinate j has a decoder if a closed K satisfies

    K(P(X)) = Xⱼ                       for distinct free variables X.    (2)

The following hypothesis will suffice.

    For every tuple p of pairwise different clean zeros,
    P(r) = P(p) implies r = p coordinatewise, for any closed tuple r.    (3)

**Theorem.** Under (3) the following are equivalent.

1. D admits a closed retraction.
2. For all A,B in D and all w, some closed Q satisfies Q A = A, Q B = B and Q w ∈ D.
3. Every coordinate has a decoder.

In particular (3) and condition 2 force injectivity on *all* closed tuples. A retraction gives 2, and the decoders Kⱼ give the retraction x ↦ P(K₁ x,…,Kₙ x). It remains to prove 2 implies 3.

Use [clean waits](binder-return.md#a-waiting-program-with-a-specified-failure-path) with common positive searches. These are finite closed expressions. The numerical recursion theorem gives their own finite texts to the search, which can enumerate β proofs involving those texts. A hit specifies answers, possibly containing those same texts. The original syntax is used throughout. To keep different indices inequivalent include an extra first-event test for equality of any pair, with answer by distinct Church numerals. Such a win is impossible. In the absence of a hit all the waits are clean zeros. This supplies arbitrarily many different clean zeros even with no other search. In particular (3) ensures P is nonconstant.

**Reading a clean output.** If p is as in (3), H is any program and H(p) = c for a clean zero c, then either

    H(X) = c openly,           or        H(X) = Xⱼ openly with pⱼ = c.     (4)

Take a join and continue to a clean stage of c. Track the supplied pⱼ on the H side. A zero cannot supply a binder. Each surviving mark is a closed zero and so can only be the entire final term. Removing internal reductions at those marks replays the path with variables, proving (4). The pⱼ may occur elsewhere as unmarked constants in H. This includes programs constructed after inspecting a proof about the written pⱼ.

## 3. Comparing several possible returns

Here is the finite diagram we use. Take a nonempty finite list of **different** clean zeros wᵢ. Suppose

    Qᵢ(wᵢ) = P(rᵢ)

for any programs Qᵢ and tuples rᵢ of zeros. The coordinates of rᵢ need not be clean or distinct. There are a finite list of sites s with coordinate indices ℓ(s) in {1,…,n}, closed unary Kᵢₛ and one closed program E with

    Kᵢₛ(wᵢ) = rᵢ,ℓ(s),
    Qᵢ(Y) = E((Kᵢₛ(Y))ₛ ; w₁,…,wᵢ₋₁,Y,wᵢ₊₁,…)                         (5)

at free Y for every i. We allow no sites and unused arguments. Membership in this certificate test is computably enumerable. Require the original equations too, but no negative information about the rᵢ or wᵢ.

**Proof.** Join Qᵢ(wᵢ) with P(rᵢ) separately for each i. In the first history mark wᵢ, in the second mark the actual coordinates supplied to P. A step outside these zeros can copy or erase them, even under binders. They cannot supply a binder at a crossing redex. Advance surviving wᵢ marks to clean stages, following both histories. A coordinate mark cannot be strictly inside a wᵢ mark. Equality with a coordinate mark is allowed.

Replace surviving coordinate marks by their respective variables. This gives a reduct of P(X). In the original history keep the wᵢ marks either inside the removed fillings, including equality, or exterior. Join these open reducts over all i. Every further open step replays in each filled reading, with exact copies of its possibly different fillings at the variable sites. Indeed an open redex already has its binder. Such a step copies or discards entire fillings and transports the exterior wᵢ marks of that history. Steps internal to a surviving exterior wᵢ mark advance that mark.

At the joint open endpoint advance the outermost exterior marks of all histories to clean stages, still transporting all histories. These marks are closed, hence do not contain any free coordinate site. A strictly inner surviving exterior mark of another history would be a proper closed zero and coincidence would equate different wᵢ. Thus the remaining exterior groups are disjoint. In the open endpoint, give each occurrence of each coordinate variable its own argument s, and give the exterior group for i a common argument at the ith position of the second list in E. Abstract.

For each history i, the actual filling at s is a reduct of rᵢ,ℓ(s). Replace just the wᵢ marks inside this filling by Y and abstract, giving Kᵢₛ. Restoring wᵢ reaches the filling by reductions inside those occurrences. Similarly restore the exterior marks of every other history. Replay the Qᵢ path with Y in place of its supplied argument, dropping internal steps of its marks. This proves exactly (5). In particular an entire filling marked wᵢ gives Kᵢₛ equal to the identity. The argument never needs disjointness between the two histories inside a filling.

## 4. Fixing two data at a time

Assume condition 2. Suppose A = P(a) and B = P(b) differ but a and b agree in every coordinate with a decoder. Take t failing (1). Choose R fixing A,B and a tuple d with R t = P(d). From here on R,d are fixed.

Prepare a tuple p of n waits searching jointly for a binary M satisfying

    M(A,P(p)) = A,                  M(P(p),B) = B.                        (6)

On success reply p = d. The program C(x,y) = M(R x,R y) would contradict (1). So the coordinates of p are pairwise different clean zeros and (6) is impossible.

Now prepare two further waits w₁,w₂. Search jointly for closed programs Q₁,Q₂ and tuples r₁,r₂ with

    Q₁(A) = A,     Q₂(B) = B,     Qᵢ(P(p)) = P(p),     Qᵢ(wᵢ) = P(rᵢ)    (7)

and either of the following certificates.

* Some coordinate of one rᵢ reaches an abstraction.
* A diagram (5) with these programs and tuples.

On either event reply w₁ = w₂ = P(p). The separate safeguard for equality of waits only operates on a first event and never forbids this later equality.

The search must succeed. Otherwise w₁,w₂ are different clean zeros. By condition 2 use the two pairs A,P(p) and B,P(p) separately at their respective waits. This supplies (7). If no first kind of certificate exists, the tuples are made of zeros and §3 supplies the second kind.

After the reply we have P(rᵢ) = P(p) by (7), so rᵢ = p by (3). This excludes the first kind. For the second kind, at each site s with ℓ = ℓ(s),

    Kᵢₛ(P(p)) = pℓ.

Apply (4) to Kᵢₛ after P. It either gives the constant pℓ on the image or decodes coordinate ℓ. In particular in the latter case aℓ = bℓ. Write c for constant and d for decode in the following table. Use E with second list x,y, and use the table at each site of its first list to define M(x,y).

| First history | Second history | Entry |
| --- | --- | --- |
| c | c | pℓ |
| d | c | K₁ₛ(x) |
| c | d | K₂ₛ(y) |
| d | d | aℓ = bℓ |

At (A,P(p)) the entries give K₁ₛ(A) and the second list is A,w₂ up to β. At (P(p),B) the entries give K₂ₛ(B) and the second list is w₁,B. Equations (5) and (7) therefore give (6), impossible.

Thus equalities on all decoded coordinates force equality of the images. If coordinate j has no decoder, take two tuples of pairwise distinct clean zeros differing only at j. Their images are different by (3), a contradiction. This proves the theorem.

### Finite fibers and a counterexample to dropping cleanliness

Replace (3) by the assumption that at each such p the fiber is finite and **every coordinate of every tuple in it is a clean zero**. Allow three chosen members of D to be fixed in condition 2. Again the conclusion is all the open decoders. In particular the fibers must in fact be singletons.

If a decoder j is missing, choose a,b as before. There are infinitely many choices of the jth coordinate with the others held fixed, so finiteness gives two different images. Choose R and then p as before. If the fiber at p has size k, use k+1 inner waits. For each i ask for Qᵢ fixing A,B,P(p) and taking wᵢ into D. The same search succeeds. After the reply all rᵢ belong to the fiber at p, so none can contain an abstraction value, and two tuples rᵢ,rⱼ are equal. In the table use those histories, with the common rᵢ,ℓ in place of the constant pℓ, leaving every unused wait at P(p). A decoder given by (4) at a site might now decode a different coordinate h with pₕ = rᵢ,ℓ. It is **the same h** if both histories decode there since p has distinct entries. In that row use aₕ = bₕ. The same two evaluations contradict (6). The choice of k can be nonuniform, after p has been chosen.

Mere finiteness of the fibers would be false. For H x = λz.x z with z fresh, H fixes every term having an abstraction reduct by β alone. Two zeros with equal H images must be equal. Apply their images to a fresh variable and cancel the last application, since neither operator can reach a binder. Every fiber therefore has size at most two. But H identifies Ω and λz.Ω z, where Ω = (λd.d d)(λd.d d). Their heads distinguish them. H is its own retraction and has no left inverse. At a clean zero the fiber contains a term reaching a binder.

## 5. Applications to label classifiers

Fix any of the exact kernels from [C016](../research/claims/C016.md). The raw labels c(u,v) have one block of all diagonals, finitely many blocks pairing (I,eⱼ) with (eⱼ,I) for distinct closed normal eⱼ other than I, and singleton classes otherwise. Both of the following presentations have the same kernel on pairs.

    ⟨c(u,v),c(v,u)⟩,                     T(c(u,v),c(v,u)).

Indeed reversal respects the kernel. The first presentation reflects both entries by Church projection and the second by [slot recovery](../formal/FrontierResearch/Slots.lean#L181). Here T(a,b) = W W a b with W = λr a b z.z(r r b a). The presentations include all their closed instances, allowing arbitrary nonnormal entries.

Distinct clean zeros are off the diagonal and cannot be any of the normal exceptions. Thus (3) holds for all three presentations, including c by itself. Neither coordinate can have a decoder by diagonal collapse.

For each presentation there must consequently be some A,B in its image and some w such that **no** closed Q fixes A,B and sends w into that image. To apply this to the unary range map P₀ of A118, which uses the two projections of its input as raw coordinates, take raw names vₐ,vᵦ with P₀ vₐ = A, P₀ vᵦ = B. For example pack the raw pairs as Church pairs. No Q can meet

    Q v ∈ D,              Q(P₀ v) = P₀ v

at all of w,vₐ,vᵦ. In the proof one cannot prescribe in advance that the missed pair be the two distinguished labels. It may be either of the two pairs involving P(p).

This excludes both C016 laws together, since they would give a retraction. It also excludes the exposed [mixed-grid correction alone](mixed-grid.md), as follows. It returns a slot from two exposed arguments. Precompose with the projections of a single input. The Ω test of [mixed-grid §2](mixed-grid.md#2-exposing-the-two-inputs) splits the result into two closed output programs in the slot. Slot recovery then gives the two correct labels at every exposed datum and two labels belonging to one datum on every input. Pair the two outputs to get a retraction onto the exposed pairs. A retraction onto the first labels would already be impossible, including the square of any program acting by reversal there and mapping all inputs into those labels. By [A118 §§1–4](finite-interpolation.md) the varying-program alternative fails and Reach(D) is contained in a proper computably enumerable set of classes in its stated setting. In fact the successful inputs w for just the two fixed-data tests above already form such a set.

## 6. Applying the test without a retraction

Let F be an injection on closed classes with no closed left inverse. Take any finite set S of distinct fixed classes with at least two members. These assumptions apply in particular to any injective example of finite count above one by [C012](../research/claims/C012.md). Use F⁰ x = x.

**Claim.** There are a clean zero p and a computable infinite sequence of pairwise different clean zeros w such that for all but at most one c in S, for **every** w on the sequence, the following is impossible. Find any k ≥ 1 and closed programs Q,L satisfying

    Q(L(c)) = c,          Q(L(F p)) = Fᵏ p,          Q(w) ∈ image(Fᵏ).    (8)

Thus even a map fixing c and F p cannot send a single listed w into the image of F. One can also ask to fix c and Fᵏ p while sending w into the image of Fᵏ, by using L = Fᵏ⁻¹. In particular all the same w work on all these powers at once. No commutation requirement is placed on Q or L. The choices of p and of the sequence need not be uniform in F,S.

Choose p failing (1) for every ordered pair of different members of S at once. Use a waiting term searching for success at any such pair and replying with a hardcoded failing pin for that pair. It stays a clean zero. This uses just a finite list of distinct classes.

Prepare countably many new waits wᵢ. Call a proposed success at index i a member cᵢ of S, programs Qᵢ,Lᵢ, kᵢ ≥ 1 and a term uᵢ giving (8), with Qᵢ(wᵢ) = F^(kᵢ) uᵢ. Search for either event.

1. A success with uᵢ reaching an abstraction.
2. Successes at two different indices i,j with different cᵢ,cⱼ, together with (5) for the following data. Set N = max(kᵢ,kⱼ). Use unary P = Fᴺ, programs F^(N−kᵢ) after Qᵢ and F^(N−kⱼ) after Qⱼ, and raw entries uᵢ,uⱼ. The two range equations needed in §3 follow by composition.

In either case reply wᵢ = Lᵢ(F p) at each index involved, with arbitrary fixed answers elsewhere. Also safeguard distinctness as in §2. By (8) and injectivity uᵢ = p at each index involved. Thus the first event is impossible.

In the second event every filling program K from index i satisfies K(Lᵢ(F p)) = p. By (4),

    K(Lᵢ(F X)) = p                    at free X.

Indeed the other case would give a closed left inverse of F. Use the same argument for j. In E put p in every site in its first list, and Lᵢ(F x), Lⱼ(F y) as its last two arguments. At (cᵢ,p) equation (5) gives F^(N−kᵢ)(Qᵢ(Lᵢ(cᵢ))) = cᵢ. At (p,cⱼ) it gives cⱼ. This contradicts (1).

So all waits stay permanent. Successes at distinct indices for different fixed classes would give the second certificate by §3 since absence of the first makes the raw entries zeros. Thus either only one fixed class occurs across all successes or all successes are at a single index. In the latter case omit this index. This proves the claim.

**Scope for the original problem.** Every closed G has the same fixed count as a closed injection F on all closed classes by [the guarded second component](congruence-feedback.md#5-leaving-one-component-free). Explicitly F returns the pair of G applied to the first projection and a contractive injection applied to the whole argument. The second equation has a unique solution over each fixed first coordinate. The use of that reduction concerns the count. It does not preserve an arbitrary retraction hypothesis.

**Next question.** Can actual finite exhaustion supply (8) for two fixed classes at two different indices? The program Fᵏ itself fixes each c and sends every w into its image, but at F p it gives Fᵏ⁺¹ p. Here F p ≠ p. Otherwise (4) makes F constant or the identity, contrary to injectivity or the absence of a left inverse. Simply replacing Fᵏ by Fᵏ⁻¹ leaves the range test at w unproved. The theorem imposes a necessary condition, with no proof that finite exhaustion violates it.
