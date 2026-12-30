# The old openings require different nodes in the actual projected input

27 December 2026, H27-0220 · [claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8109692858) · base 2d6fe3160a8816a06a16f183d0a870122a509a89. Private ordinary argument. No changes to the candidate or gate. Only necessary conditions on a minimizing approval, conditional on the fixed installation and the visible comparison. No solution of Q001.

## Target and assumptions

Take the [sealed version 2](../../../../../experiments/dec27/swarm/LB/candidate-v2.md) and suppose P and b(K) merge. Use the premises of the [earliest visible comparison](../../20261227-0121/anchor/visible.md) with the [extra-site review](../../../../../reviews/dec27/coordinator/extra-site/review.md) and the old-pair and minimum assumptions of notes/resolution/{heights,retained-key,padded-minimum}. The long chain of premises includes the actual dispatch and least switch argument. We do not certify the installation here.

For any minimizing approval at a key c equivalent to K, take the literal trial x ⇒ᵖ T ⇐ᑫ F_c(x), index i, h=a(x), L=h+i+2. The reduction from the right within the old operand is B₀ from x to U. Form the grid

    u₀=x, u₁=U, B_j : u_j ⇒ᑫ u_{j+1}, A_j : u_j ⇒ᵖ C_j[u_{j+1}],
    D_j = A₀ ; A₁ ; … ; A_{j−1} nested in those old slots.

The A's and B's are actual residual projections, with common choices canceled. Each C_j is an open reduct of a field. In particular every step over the closed designated operand transports it once without interaction. Count nodes of a de Bruijn syntax tree without sharing, one for each application, binder or variable. An idle B₀ forces all u_j=x.

We prove the stronger prediction

    |u_j| ≥ t_j − 1 ≥ j   for 1 ≤ j < r,

for the starts t_j on the chosen comparison below. In particular no trial whose B₀ idles can minimize, even at arbitrary p. More generally even one insufficiently large u_j in the explicit window below suffices to exclude a minimum. This concerns actual input sizes. It neither bounds expansions in the general grid nor rules out a q=0 approval of full height.

## How long the test lasts

Use p≥9 by the padded-minimum result. Put a(U)=h+d. The field lower bound and ceiling give 0≤d≤ceil(p/8)−1. Take a visible reading S of x of length l≤h+d+1 with earliest first disagreement r≤l from the prescribed D path. All r chosen pair applications on S already exist before comparing. Existence uses the prior one-field deferral or the C0 short proof. For j<r, complete just the starts t_j made by D_j/S down the old lineage of the bottom P of S. Restrict at the j-th matched child, and prepend the j B paths. This gives another reading of length l+t_j−j with visible disagreement by r−j, by prefix consistency and the residual cube. Thus t_j≥j+1. At the mismatch the print bound gives

    h+i+1+r ≤ l+t_r,       8t_r ≤ rp+7.

Let n be the full record bit length, s the sum of application counts of the p written source trees on the left. Zero-based shortlex with no omitted words gives 2^n≤i+1, even when earlier indices were padded. A tree with a applications has a+1 leaves, each at least three bits. Each application uses two bits. Counting the p trees, two unary budgets, and c,x,T at least three bits each gives n≥5s+4p+11. Define

    N = 2^s · 2^floor(n/2).

Then r>N>n≥|x|. Indeed i≤d+r(ceil(p/8)−1) by the two inequalities and l≤h+d+1. But d+N(ceil(p/8)−1)<i by the bit estimate. The arithmetic is checked in Cost.lean and Marker.lean. Thus one may simply test j=n+1 in the stationary case. This uses no estimate on the computational cost of a shortest reading.

## A unique last large result bracket

Number the nodes of x, decorate S and D_j by the same ordered words as padded-minimum §3, and use br for the count of all nested brackets. At a contraction with application label a, binder label w, prefix the result by a R[w]. At each substituted variable with label v prefix its inserted copy by v A[w]. The result prefix goes first at a shared root. Each node word is transported whole as a contiguous interval, copied, erased, or embedded inside a bracket. In particular an embedded bracket cannot later emerge at top level.

Use the actual projection D_j/S, serialized inside first in each round. At its starting literal P=B B, call the word on the **body root of the right B** W. This is the outermost application in x M x D I (x x), not the word of the binder. Let b=br(W). Write l_k for the operator binder word at the k-th old B B start (k=1,…,t_j). The two facts needed are

1. br(l₂)>b and br(l_{k+1})>br(l_k) whenever the next start occurs.
2. For every k≥2 the root of the k-th opening at the comparison endpoint has a word ending exactly in R[l_k] W.

Here is the calculation. The half supplied for s and the half used at B M are copies of the previous right B, through the second and first variable respectively. The right B is closed and normal. Only its binder root is prefixed by substitution, with the whole body carried unchanged. Repeating via the two unguarded s's, the body-root word of every right half, and of every left half after the first, is therefore W. For the B M operator the prefix includes A[l_k]. Upon firing B M, its body root becomes the outer application

    M M M D I (M M)

which still has W as suffix and now contains R[the B M operator word] at top level. After the selector supplies i,l,d and the decoder's j supply, this very application fires to supply r. The application word passes as a prefix into the s binder. Neither work in the discarded M M nor under intervening binders changes that root history. The left s then inserts its B with A[the s binder word] at the root. This gives both strict bounds, including the contribution of the entire W. This needs no affine formula for charges.

At an old B B start, substitution in the left body never replaces its root application. Hence the new root word ends in R[l_k] W for k≥2. The root is an application of the zero H=B M B D I to its separate terminal P. It never fires. It is carried once under the marked old positions, including any pending decoder supplies, with the old slot protected through the guards. Even an additional prefix at its root would not change the suffix. This proves fact 2. Thus the **last top-level R whose contents have charge above b** at that root has charge br(l_k). Distinct k≥2 give distinct readings of that last bracket.

## Why this counts actual nodes before the reading

For each k separately, its B B contraction is a residual of a particular written selection of D_j. This uses the literal residual tiles, not a triangle with extra steps. Cut the written path immediately before that selection, serializing inner selections first. Put a fresh bit on that redex occurrence. Transport the bit on live redexes by copying, erasing, and deleting at firing. At the firing of a marked redex, tag the R it emits with the bit. No other firing introduces the bit. The bit is passive and does not change charge.

The labelled tile still commutes. For an inner step in an operand the same tag is copied into every retained copy, or erased on both presentations. In the body, substitution at a variable prefixes the whole inserted word, preserving the tagged bracket. An enclosing substitution does not pass between a surviving redex and its operator lambda. When both sides select the same occurrence each emits its own identically tagged R before cancellation. Disjoint steps commute. Apply these exchanges starting at the cut, with the already projected S path there. On the projected arm one tracked copy pays exactly the chosen B B, so the R at the final protected root is tagged. On the written arm the only live bit is immediately fired. Every later tag there comes from transport of the resulting bracket, also when the final S/D_j is run. There is no presumption of a bijection of events across duplicated copies.

At the written endpoint of D_j that particular top-level bracket must therefore have a top-level ancestor in a node word. It cannot be newly created on S/D_j or extracted from a nested word. It lies **in u_j**. The j matched fields place the final chosen opening inside the deepest prescribed old child. This is already true in the actual rectangle because those first j marks were displayed on both sides, persist, and coincide. The child of the D_j endpoint is closed and under the permanent last application of a neutral pair. No exterior substitution can supply an input there or prefix the child through that edge. Thus restriction to u_j is valid even for the root of that child.

The entire ancestor node word is a contiguous top-level subword of the final root word. In this ancestor its tagged bracket is therefore also the last R above threshold b, since everything later lies within W. Forget the bit and run the same decoding separately on all node words at that **single** written endpoint. The distinct br(l_k), k=2,…,t_j, each occur among the decoded numbers. No one node can supply two, regardless of how often the reading copies it. This proves the claimed size bound.

## Consequences and checks

This addresses a gap in simply charging copies of one initial redex. They can be arbitrarily numerous as the finite control with Z shows. Here different *successive* old charges on one chain must survive simultaneously at different sites of the written endpoint. No assumption on how many copies of one charge survive is needed. The test holds for all j before the first discrepancy, without restarting S at each comparison.

See birth.py and birth.log for tests with the guarded finite filler, a heavily altered body-root label, changes to other histories, terminal work, early M M and all four guard positions. The synthetically altered labels test a word identity, not reachability. Marker.lean checks decoding, the distinct-host count and window size, assuming the word and transport facts. No Lean proof of lambda residuals, the dispatch, or the full problem. The counterexample search should now focus on **growing** projected inputs, especially the first B step that duplicates a necessary site. There is no known upper bound here on |u_j| for general q.

## Shorter provenance certificate, using only existing word rules

One may avoid a new type of live bit. Fix the single pre-step cut of the written selection and prefix its operator lambda word by one fresh *letter*, used nowhere else. Project the rest of the same rectangle with the usual ordered histories. This is possible even for an originally parallel choice by serializing the inner choices before this one. Ignoring the fresh letter gives the previous words and preserves br. The selected projected copy has that extra letter on its operator lambda, since a surviving residual receives no prefix between application and binder. Its permanent root therefore has the letter directly inside the particular top-level R before W.

On the written path the very next contraction puts **every** occurrence of the fresh letter directly inside R or A. Any later step may erase or copy a word, and may surround it by more brackets, but cannot open it or change A into R. Hence an occurrence directly inside a top-level R at the final root can only descend from a top-level R at the written endpoint of D_j. The entire word at that node reaches this root contiguously, and decoding is unchanged after removing the letter. This uses exactly the established residual invariance of the ordinary words, with no counting of copies or occurrence-wise invertibility assumption. Freshen separately for each desired payment. There is no need to change the unmarked history shared across the tests.

## Operational closure after the reviews

The generic-copy objection required spelling out the passage from one *written* syntax tree to arbitrarily many residual copies. See Origin.lean and Transfer.lean after Cost.lean and Marker.lean. Run bash transfer.sh. All four concatenated SHA-256 d5972138bf83401e67e5a1a7ca1e7861354ed304ebe9ff45fd5d6e7a38a5813b.

For the restriction inside u_j, keep just two quantities in each word. The bit hot records a direct top-level occurrence of the fresh letter. The trace lists, in order, all top-level R's with their contents' bracket counts and the hot bits of those contents. At the written endpoint every hot bit of a node word is false, since the special letter was already enclosed by the immediate firing. After forgetting the bits in the trace, all replays have the same list H of traces of costs, one per literal node of u_j. The freshening changes no bracket count. Each starting node satisfies OK by Generated.saved for its own entry in H.

The projection commutes with substitution. Shifting de Bruijn indices leaves the data unchanged. At an insertion concatenate the variable prefix and the lifted operand root. The intervening A contributes no top-level R and encloses all its own letters. At a contraction concatenate the application prefix, the one emitted R with the actual charge and binder bit, and the substituted body root. This is Transfer.Red.beta with n the actual charge. Contextual beta uses the other three constructors. Serialize each inside-first round, avoiding any fresh redex. The continuation restricted to the protected closed child is therefore a Star. The theorem Transfer.hostBound gives k≤|H| for k distinct increasing charges above the suffix bound, allowing a different marked continuation and arbitrary copying for each charge. At the chosen final node the designated R has a true content bit. All the R's after it are within W, hence have charge ≤br(W). This supplies the remaining hypotheses. For the exterior variant, erase the single old child to a fresh inert variable under its neutral pair and omit work inside that child. Give the placeholder the empty trace (Generated.blank), hence it needs no node of H. Exterior substitutions are vacuous there. One may equivalently use a closed inert placeholder with empty labels and no internal work.

This checks the projected de Bruijn transport and decoding in Lean. The choice of actual projected copies through the rectangle, commutation of full ordered words, closure of the old boundaries, occurrence and print lemmas and the specific B calculation remain ordinary. The original concern and the subsequent conditional reviews are retained separately. The finite fresh.py tests involve fan duplication, erasure, an external half arriving in the chosen redex, that same supply under the reference list, and a pre-step inside a chosen operand.
