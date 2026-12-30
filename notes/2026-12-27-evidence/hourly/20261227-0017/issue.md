### A synchronized fork obstruction, a 19-step countertest, and the middle operand

[H27-0017 scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8107323630) · [2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89) · [prior path graphs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8106535022) · [ancestry assumptions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8106682886). Original v2 only. The [separate return test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8107706222) concerns addresses on a common path. Here we retain the same letter even at the ends of the nested paths.

**1. A necessary local deficit.** Write Q(0,w) for true. In Q(n+1,w) inspect position n mod 8 of the list A A R R both R R A, counting from zero. For each required kind k there must be an outer k-entry whose payload satisfies Q(n). At “both” the two entries must occur in the same word. Each complete old transfer increases this demand by eight because the d supply puts the same binder history inside both R and A.

Assume B2's ordered links Wₗ=w[a], Wₗ₋₁=w[b] on the same fresh-U word, last selection Wⱼ, j<r, r+i+1≤d+t and p<8(i+1−d). There must be a node u of U, 0≤n≤p−9 and a kind k required at n with

- a(u) containing an outer k-entry with Q(n+8) inside,
- b(u) containing no outer k-entry with Q(n) inside.

Otherwise Q(l+8,w[a]) implies Q(l,w[b]). Induct on l. An outer entry from w keeps its bracket and uses induction inside. An entry from a(u) has a replacement in b(u) by the missing-deficit hypothesis. Apply this separately to both children within the same ambient word. The depth bound p on a(u) gives n+9≤p. Chaining yields 8(t−1)≤p+8j, impossible. At p=9 the requisite entry is A with one complete fork inside, while b(u) has no outer A.

This is strictly more discriminating than all individual periodic tests. In the earlier R π R relay the suppressed-letter forest v grows to R[R[v]] R[R[A[v]]] A[A[v]] A[R[v]] v. A fork needs both kinds at a node with RRAA below each. Internal non-root nodes are unary apart from earlier roots. No root admits RA, and no A child of a root admits RRA. Thus no full fork anywhere. Nevertheless five layers force positive cycles for every mixed period. Rotate by four symbols, replacing Z by RR AA AR RR and Y by RRA AA RRA. These are paths to the same original right binder. Repeat the period five times, take groups of five tokens and traverse backwards. Each transition costs eight and consumes at least ten, returning to the starting phase.

**2. A closed comparison meets even the simultaneous demands.** With M=λi l d.d and I=λz.z set

    L  = λx.x M x
    D₂ = λj r s v t.F_c(s t)
    R₂ = λh.h I I D₂ I I L
    D₁ = λj r s t.s R₂ t
    R₁ = λh.h I I D₁ I I L
    X  = L R₁

F_c is literal field insertion. Each L Rᵢ with any further arguments takes five head steps to Dᵢ I I L Rᵢ. Four more give L R₂ R₁ on stage one. Five more after the second five give F_c(X). Thus p=19, q=0. In each stage L passes through two argument prefixes, the i,l results, both choices at d, the j,r results and the s insertion into the next L. Further supplies prefix the exterior only. The very same left binder in the old X therefore has two full nested blocks back to the original L. The idle right arm repeats the identical comparison inside the old operand. After j splits all 2^(2j) choices reach that same letter with matched sibling contents. A genuine selected L is still **not B**. It is closed normal and has the wrong arity. This is a countertest to inferring impossibility from synchronized histories alone.

Off-key c=Ω passes. Some c=βK also passes at its actual assigned index. Otherwise this computable test of the literal record would decide equality to K. Given a decider, let G on numeral n test the code of term n applied to numeral n, returning Ω on equality to K and K otherwise. Evaluate G at its own code for a contradiction. This is existential only.

**3. Why it cannot minimize.** Whenever x reduces to a literal Ω a b d there is a reduct Ω c₀ v₀ p₀ of x reducing to *every* such endpoint. Factor one reduction by [exact weak head factorization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/formal/FrontierResearch/WeakHead.lean#L284), obtaining a head prefix to u c₀ v₀ p₀ with u reducing to Ω. Reduce just u. Other head prefixes are comparable. Once u can reach Ω no further head step consumes any of those three operands, by confluence. Hence their internal reductions supply all other endpoints. In particular X reaches F_c(X) by head steps already. Every positive reading of X descends from it. At a minimum h>0 and the print floor e exceeds h, contradicting [the field bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/heights.md#5-the-old-height-and-the-minimum). It would be invalid to conclude no finite reading exists, since a reading may hit a print.

For any minimum take the written endpoint Ω k v₁ t. Holding v₀ fixed and advancing just the other two operands to k,t preserves h. Join the shortest reading's external key and terminal independently with those advances, leaving its entire middle argument unchanged. But the written endpoint has height ≥h+1. Therefore no free path v₀→v₁ exists. Project the written arm across the common-source prefix and then a shortest continuation. The bottom P must open on the latter projected edge or height would stay h. Since h>0 this selects an actual nonfree ancestor in the intermediate **middle** path. Next question is how it relates to the old selection on the distinct reading through U.

Lean 4.33.1 stdin PASS on the conditional simultaneous test, relay forest, and the unrestricted common-source, absorption and component lemmas. Local inputs SHA-256 `f1ff029d842a44e4ca0b78da4b67f6564e3ff7155413b0ab1d4bd57243e539d1` and `3372f2c600f1ad06ef5b301e50166410e57b999a44c01843482346705d220793`. Axioms at most propext, Classical.choice and Quot.sound. Python finite filler replay checked 4,16,64 paths in three iterations. Independent review checked the 19 head steps. Transfer to actual openings, the height application and the diagonal argument are ordinary or conditional, not formalized. No repository write, integration or clean checkout reproduction. Q001 open. All H27-0017 scope released.
