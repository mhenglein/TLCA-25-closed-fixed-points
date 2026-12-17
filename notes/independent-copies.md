# What can distinguish two uses of the same argument?

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7794995351) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7795080726) · [Review](../reviews/independent-copies.md)

In the [§95 construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#95-replacing-leaves-independently) a proposed proof excluding a third fixed class needs a certificate for a term with one label changed. A single source may produce that label at one position and an indispensable field at another. Can we change the source so as to separate the two?

**A restriction on any such program.** There is an exact formula for full tree depth in an arbitrary context of labels. In particular a uniform operation on P and S cannot produce a damaged tree at one input and an intact tree at the other, even if the damage is just one missing leaf arbitrarily far down. The formula works before using P ≠ S.

**An obstruction on a fixedness proof.** A single closed spelling of S admits a comparison where the conflict of [Masked returns §5](masked-returns.md#5-why-two-stages-of-substitution-change-the-test) persists through all further joins against that spelling. The register storing the hidden field is examined at every turn. A different choice of host still gives a finite proof. Thus it matters whether one must use a specified proof and whether one can change the sharing.

These are ordinary proofs in pure β. They concern the earlier unthreaded lists and their actual generators. There is no exclusion of all possible finite certificates and no total count here for the [original problem](../research/problem.md).

## 1. The depth formula

Write ⟨x,y⟩ = λs.s x y. Use the two [normal lists](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#14-reserving-a-single-pair-of-recursive-calls), with their different Scott successors and the guarded front program with head t at a free index t. Write Lᵢ(t) for a whole installed label with old payload t, taking its binder fresh and clearing the initial identity gates. Put

    B[t] = ⟨L₀(t),L₁(t)⟩,            Ω = (λu.u u)(λu.u u).

The operator F gives B[t] on t, up to β even at a free variable. Assume all prints represent S and S is fixed, as proved by the rows before separation. The depth argument only needs that the prints have full trees.

Let d be the greatest depth to which a term has a full tree, allowing ∞. At depth zero there is no test. At depth n+1 require a forward reduction to a pair with both fields finished and **every** payload having depth at least n. Use the initial side and level in each field, allowing any finished forest there. At a payload keep the enclosing names free. Require no agreement among siblings. At each finite depth the property is β-invariant and stable under substitution by [§95](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#95-replacing-leaves-independently). Old wrappers persist in any finished continuation and new prints are full. In particular d(S)=∞ and d(B[t])=1+d(t). No normalization of payloads is required.

For any context C with arbitrarily many occurrences of its indicated hole, any i and any t,

    d(C[Lᵢ(t)]) = min(d(C[Lᵢ(S)]), 1 + d(C[Ω]) + d(t)).                  (1)

Use capture-free insertion, possibly with shared free parameters. Infinities obey ∞+n=∞. The term Ω in the formula replaces the **whole field**.

**Where the cost enters.** In a witness of n levels, track the inserted labels as in [§4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#4-from-one-label-to-infinitely-many-solutions). Absorb an application into a mark when the label supplies the binder, recording the operand with its own original reading. Outside reductions carry, substitute into, erase or copy these units. Replay can leave the interiors unchanged, retaining applications to their replayed operands. Stop on each branch at the first field reached by a mark on the exterior. Count the two fields of the first pair at level 1.

Here are the precise possibilities. A bare label is unsolvable with a binder. A label applied once is a stage of level zero up to reduction, with no binder reduct. An additional application has a permanently binderless operator. In the finished exterior the code, numerals, and variable-headed wrappers are solvable. Proper prefixes of generator spines reaching binders contain the local wrapper name free. A stage can only be matched at a whole block boundary by exact head factorization, so a once-applied label cannot match a positive level. It cannot be a terminal or a nonempty tail either. The terminal can expand to a nonempty tail and at the five successive stage stops the immediate operator can still supply a binder. Extra applications cannot give a nonempty tail since its operator is a positive-level stage. Thus the hit is either a bare label at a whole field or a once-applied label at its whole level-zero body. All other outermost marks are inside payloads.

In the second case the operand Q must act as the field variable a on a fresh v. Indeed the forwarded generator at the block boundary is the normal one of the required side. Its successor fixes i. The protected print E(t′) in that generator at a fresh index t′ gives

    Q E(t′) →* a E(t′),                 Q v →* a v.

This is the argument of [(51)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#31-what-a-program-can-do-on-the-two-answers). The head t′ of the normal print means surviving copies are intact and t′ forces the one exact occurrence. The equation on v persists on replay with changed labels in Q, since no unsolvable label with any operands can occur in the normal target a v. The initial stage after this receiver is therefore convertible to the ordinary stage on t. For a bare label use a itself. In either case a hit at level j in the witness requires d(t) ≥ n−j by persistence of the old payload. Conversely any replacement payload of that depth suffices there, since one can supply the initial field and ignore any extra expansions. This argument uses the **actual** guarded generator, including its test at the free index.

**Proof of (1).** Suppose d(C[Lᵢ(t)]) ≥ n. Replay up to all the first hits using S instead. This proves the first bound. If d(t)<n−1, every such hit is at level at least n−d(t). Replacing the entire label by Ω works through level n−1−d(t), since the corresponding marks have stayed inside the last payloads or disappeared. This proves the second bound. Otherwise that bound is automatic.

Conversely let the two bounds hold at n. If d(t) ≥ n−1, replay the S witness to depth n with t as just explained. Otherwise put q=n−1−d(t)>0. A q-level witness for C[Ω] replays with a fresh variable in place of Ω. Indeed Ω has only its self-loop, supplies no binder and cannot be an exterior piece, even with operands. The spine headed by Ω has no matching generator, index, wrapper or required head. Thus all surviving occurrences in this witness are inside the final payloads. Keep that open prefix. On filling with Lᵢ(S), **each** of its final payloads has depth at least n−q. This follows by joining with the n-level witness and completing again with its old wrappers retained. Apply the first case of the converse separately in those contexts, since d(t)=n−q−1. Fill the prefix with Lᵢ(t) and append these witnesses. This proves (1), also for infinite depths by testing all n.

For a simultaneous list of holes put the default Lᵢ(S) in each. The answer is the minimum of the all-default depth and one term

    1 + d(C with just this default replaced by Ω) + d(t)

per hole, using its own side and payload t. To check this consequence of (1), the default depth caps every specialization. For the other bounds, set all but the indicated label to their defaults, which can only increase the answer. Conversely, at depth n take a witness on all defaults. Whenever the earliest hit of a given hole is at j ≤ n, the term with just that hole set to Ω has depth **less than j**. Indeed along that branch the replay gives a whole Ω field or the body Ω Q. The latter cannot be a stage even after further reduction. At earlier layers keep the other branches only as far as needed to expose the chosen wrapper. Its retention and β-invariance rule out depth j. Thus the individual bounds require d(t) ≥ n−j at every first hit. The simultaneous replay now works, including inside the receivers.

## 2. Consequences for certificates

**No interpolation by the original operands.** For any full t the right side of (1) just gives the default depth. Using both fields, every context H satisfies

    d(H[B[t]]) = d(H[S])              if d(t)=∞.

In particular d(H[P])=d(H[S]) for the other fixed point P. More generally this holds on all fixed inputs. The number of occurrences of the argument of H is immaterial. With the other field intact, a whole Ω in one field already defeats the first level. A single Ω leaf in a finite B tree with other leaves P or S defeats the next level below that leaf, by the old wrappers at each preceding level. Hence **no** H can preserve a full answer on S and give any of these answers on P. One can include a projection and repacking in H when the desired outputs are fields. No assumption on normal forms enters this result.

**Guarded equations.** As an application, to certify full trees one may use a finite family of equations

    Xⱼ = Cⱼ[Lᵢ₁(Xₖ₁), …, Lᵢₘ(Xₖₘ)]

where each Cⱼ with the default labels inserted is independently certified full. The indices and contexts can depend on j. Induct on depth using (1) simultaneously. One can use template parameters with actual substitutions on the next calls, provided the default proofs are uniform and recursive insertions avoid capture. The proof also works with conversions modulo the additional closed equations identifying **all periodic terms**, since these preserve depth in every context. Indeed periodically returning terms and all their predecessors on the cycle are full and each is a B application up to β. Thus a finite proof of such an equation may use ordinary congruence and β, with finite witnesses of the periodic equations. It need not find a common β-reduct of the two sides.

This gives another sufficient test in [§95](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#95-replacing-leaves-independently). It requires an actual proof of the displayed equations for the changed expressions. Identity on the original periodic inputs alone would give no justification for masking a field.

## 3. Sharing in an actual fixedness comparison

We strengthen the [initial pair test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7795080726) by putting the shared occurrence one position further into a register. Use fst and snd for the two Church selectors. Write a pair applied to fst or snd for its projection. Set

    D = λx.⟨L₀(x),I⟩,              E = ⟨L₀(P),I⟩,             I = λx.x,
    push(w) = ⟨E,w⟩,              G = λg.push(g g),            Z = G G,
    Wⱼ = pushʲ⁺²(Z),              read(w) = w snd fst snd,
    R = λr w.read(w) B[r r push(w)],        Tⱼ = R R Wⱼ.

The read uses the second entry, counting from one, and its second field. Every Wⱼ advances to Wⱼ₊₁ by the step Z → push(Z). In particular

    Tⱼ →* B[Tⱼ₊₁],                         Tⱼ → Tⱼ₊₁.

Every Tⱼ represents S. To use the [open choice rule](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#36-allowing-any-effective-collection-of-infinite-runs) replace just B in R by a free f applied to the same argument. The same reductions give the open fixed-point equation. Installing F and reducing under the two binders gives R.

Use the closed spelling V below. All displayed expressions are macros, with capture avoided. In particular the first E in K is **independent** of d.

    K(d) = ⟨E,⟨d P,Z⟩⟩,          A(d) = R R K(d),
    V = (λd.⟨(d A(d)) fst, L₁(A(d))⟩) D,         U = B[T₁].

To specify source sites use the following initial sharing wherever a label is built in V, including under R. With the actual normal generators fᵢ,gᵢ containing the field variable a, put

    Lᵢ(x) = λa.(λf g.f f g o (a x) (g f g o)) fᵢ gᵢ.

The two steps here give the installed field on the nose. In Wⱼ,Tⱼ and U on the target side use installed fields throughout. This convention only specifies the starting syntax. Release all shares for the comparison.

V reduces to B[T₀] on using its two kinds of calls of D. On the left expose T₀ in each field. On the right advance the two register tails by one step each. This gives

    V →* B[U],                           V →* U.                          (2)

So V = U = S. On the left mark the first field of the independent E in K in **one** occurrence of A. In the corresponding payload U of B[U], each T₁ has that field marked at register position two. It started at position one and moved on insertion of E. In the right U the field at position two comes instead from d P. Its binder is shared at the source with the one producing the **exterior** first field. The pair returned by d P is important here. A separate source mark on the call d P marks the entire pair, including the part needed by read.

**Attempt to change D.** Suppose D′ gives ⟨Y,I⟩ on P, where Y is a damaged first field, meaning d(⟨Y,L₁(S)⟩)<∞. Its actual other operand changes to A(D′). This operand is still β-equal to B[t] for a full t. Indeed the first read still yields I. On every later turn the read uses an intact E. Induction gives all depths. Now apply §2 with

    H(z) = ⟨(D′ z) fst,L₁(S)⟩.

The answers on P and A(D′) must have the same depth. Thus D′ cannot also supply a full first field at the exterior. This rules out assigning an arbitrary free filler to the hidden field by one ordinary operation on the supplied arguments. It includes preserving the other projection just up to β and permits total change of the rest of D. Neither (2) nor this interpolation obstruction uses P ≠ S.

## 4. Persistence through arbitrary joins with V

Use the [OR marks and coverage rule](masked-returns.md#2-a-certificate-permitting-independent-fillings) of Masked returns. A marked binder sends a mark to the argument and result roots, a marked variable marks its replacement and a marked application the result root. Marks elsewhere are retained or copied when their nodes survive. A mark covers itself and everything below it. Call a site safe if replacing its subtree by a fresh letter leaves all finite depths. This includes every hideable site of V in the separated case by [§3 there](masked-returns.md#3-simultaneously-exposing-the-sites). We prove the obstruction even with **all safe sites**. The assumption of safety here is semantic and is not used as an acceptance test.

Carry the one left mark of §3 to the indicated U. There is no comparison of the following form covering its descendants.

* Take any forward reduction of this U.
* On the right take **any finite family** of forward reductions from V to the same endpoint. Start at any safe sites of V and take the union of the final marks.

**Checking the source.** First carry a safe site on the specified right path in (2) to U. It suffices to use the following restrictions on the resulting marks.

1. At the outer B no mark is on the exterior, including the generators. Likewise the two copies of R in each T₁ cannot have marks in the B exterior of their bodies, or at the roots of the recursive applications or on either occurrence of r in r r. These statements concern marks reaching the installed syntax from the shared source.
2. In W₁ no mark lies at or above the indicated first field of entry two. In the body of R no mark lies on the path from the root of push(w) to the occurrence of w in it. Marks elsewhere in the new entry E are harmless.
3. No bit can be at the root of T₁, its partial application R R, an R binder or the body application read(w) B[…]. Marks that stay in the read operation can be ignored when comparing the final operand, and must disappear when the result pair alone remains.

Here is a verification. By the mask rule a safe bit must stay safe at every descendant. In particular, a bit reaching the root of a required pair on the literal display through old wrappers is impossible. The same holds on its variable spine, on a field binder, at a root of the stage or tail, or on a wrapper outside the payload. Pair heads persist. A stage root bit stays on the stage root through every block, a tail bit on the whole tail, and the old wrapper travels intact. A bit in an untouched normal forwarded generator or index survives in such a position on every further finished expansion, including at the continuing root or terminal. These bits cannot all end up in payloads. Formally, a successful fresh-letter witness could be replayed with the original syntax. Its bits would then be below the required exterior. Take a labelled join with the displayed computation and complete the exterior again. This contradicts survival outside the payloads, as in [the union argument](masked-returns.md#2-a-certificate-permitting-independent-fillings).

For clarity, in the shared label expression the administrative application and binder roots contribute to the stage root. Each site in the supplied fᵢ,gᵢ has an untouched copy forwarded as a generator argument. In the installed spine any operator-prefix bit reaches the stage root by completing the block. For a terminal prefix it reaches the nonempty tail root on completing the terminal. Each occurrence of f or g used as a generator argument has a continuing copy, and the original o persists at that same level. The wrapper head and its application move whole. This accounts also for the local bound occurrences in the sharing expression. Sharing prevents a separate contribution just to the interior of the very first generator used as operator.

Now open the required calls. Root, partial application and binder bits in R applications reach a required pair root. For the second R copy use the next call, where it supplies the operator. This also treats the two r occurrences in each body. The B exteriors in both copies are thus tested at actual required pairs. In a read, taking snd of the register, fst of the resulting cell and snd of its entry returns I. Each consumed pair root or spine transmits a bit to the selected result and thence to the required pair. This tests the path to w in push(w) at the next turn, and all strict ancestors in the register of the indicated first field, including the root of d P after installation. An operator bit still present when applying the final I would again reach the required pair.

Finally a mark on the indicated **field binder** in W₁ could only have come from that binder in D. The field is already a literal abstraction in D, underneath its result pair. Application and substitution prefixes outside the pair stay outside this field or enter its payload argument. But this same binder in D supplies the exterior field via fst. A mark on it would violate safety. This finishes the source check.

**Comparing endpoints.** For one arbitrary right arm take a labelled join with its specified path to U, carrying its source bits. This uses only labelled confluence from one source. Extend the left endpoint by the same unlabelled steps. Do this for every right arm in turn, retaining earlier alignments. It is enough to show that after this refinement, in a comparison starting at U on both sides, some left mark survives and no descendant of the distinguished field binder that we follow can be covered. Coverage would have persisted.

At a pair B[Tⱼ] restrict to an old wrapper in the first field. At least one copy survives on the left even in an unfinished endpoint, by the fresh-payload argument of [Growing inputs §2](growing-inputs.md#2-size-and-cancellation). In these exteriors all right marks started in old payloads. To cover a position inside this left old payload they must be in the **same** wrapper. Different wrappers with head a and closed payload cannot nest, and marks inside such a payload stay there. Discard right readings with no such overlap. Restrict the other readings to the same subterm. Use this argument also for the initial U.

For Tⱼ with j ≥ 1, follow the marked field at entry j+1 in Wⱼ. On the right there is no bit at or above it within Wⱼ. The following is induction on the common endpoint size, using exact weak-head factorization with bits. Moving a head contraction first just substitutes the same marked argument into the same marked body. No signs on a new application root enter the inside of its final argument.

* At an application stop before supplying Wⱼ, the final operand is a reduct of Wⱼ. Its first j+1 entries persist as literal pair frames. Inside the specified entry the field binder survives, and a right bit strictly below this binder cannot move above it.
* At an application stop after supplying Wⱼ the last operand is a reduct of B[Tⱼ₊₁]. These cases cannot be mixed between the readings. A register's second field is a cell with a pair head while the second field of B has a binder with a binderless stage body. In this second case ignore any marks in the operator and restrict to the last operand. At a pair endpoint the read has already returned I and the same B[Tⱼ₊₁] comparison applies directly. There can be no safe mark transmitted to this pair head. In both cases use the old wrapper restriction above to obtain a strictly smaller comparison on Tⱼ₊₁.

The mark in the retained register has moved to entry j+2. On the right the new preceding entry is disjoint. The path to the old register is unmarked by item 2, and no exterior mark was added by the two substitutions. Items 1–3 still hold for the recursive code, which is copied intact in this factorization. Thus the induction applies simultaneously to all the surviving right readings. The same descent with no right readings proves that the selected left mark cannot disappear altogether. This proves the assertion for arbitrary joins.

**Scope.** Every term used for the comparison is in the known class S. A different host suffices. In Tⱼ one can allow an arbitrary first component of each entry while keeping its second component I. For example the family

    R R ⟨⟨x,I⟩,⟨⟨y,I⟩,z⟩⟩

always exposes B with its input again in this family on changed arguments. Take x arbitrary at the initial hidden entry, and supply the new tail as z on each return. This is a finite template proof of full trees. The example rules out forcing a successful comparison **back to V** and using an interpolator on the old operands to avoid changing that host. It gives no obstruction to choosing new hosts in general.

## 5. A proof rule allowing changes of host

Here is a larger closure for §2. It need not enumerate all full terms. Let a relation R on closed terms be given. Write E(R) for closure under β, symmetry, transitivity and insertion into arbitrary contexts. Write G(R) for the pairs F a,F b with (a,b) in E(R).

    If R ⊆ E(G(R)), then d(H[x]) = d(H[y]) for all (x,y) in E(R)
    and every context H.                                                  (3)

Indeed suppose d(a) and d(b) agree through level n, meaning each threshold up to n has the same truth value. Then d(H[F a]) and d(H[F b]) agree through n+1. For F a = B[a] use the two-hole formula with the two sides and the same payload. A threshold up to n+1 asks at most level n of the payload. This includes agreement on a finite depth less than n.

Now induct on n for contextual agreement through level n on E(R). Level zero is automatic. For the step, apply the preceding paragraph to get contextual agreement through n+1 on G(R), hence on E(G(R)) by composition. This includes R by assumption, so it includes E(R). The [Lean test](../reviews/independent-copies.md) uses closed application contexts since any open test in one placeholder can be abstracted. If one wants agreement with free parameters, keep those parameters throughout the proof and use capture-free contexts.

One can replace G(R) by the pairs **Lᵢ(a), Lᵢ(b)** with (a,b) in E(R), choosing either side at each use, by (1). In either version a finite R with finite derivations of its premises is an effective rule. It still works for a family of pairs given by templates on arbitrary closed arguments if one proves the inclusions by finite calculations at free parameters. In particular it allows a circular derivation of equality in all depth tests when both sides are nonperiodic. The two terms need not be β-equal. For instance take R consisting of (P,S) and (λz.P,λz.S). Use the first pair below F to recover it, then abstract over an unused name. The second pair consists of nonperiodic terms since a pair uses its selector binder at a permanent head position. Its two sides are inequivalent by the earlier separation result, as one sees by applying them to I.

The same calculation gives a characterization of the **numbers** tested by the stronger rule. Consider an equation system as in §2 with fixed contexts and at least one closed solution tuple. Give each right-hand side a constant bound equal to its all-default depth. For each use of Xₖ as a payload in equation j put an edge j → k with length one plus the depth in its single Ω test. Then d(Xⱼ) is the minimum, over finite paths starting at j, of total length plus the constant bound at the last vertex. Include the empty path. This follows by iterating the minimum formula, since after n edges the cost is already at least n. Every solution tuple therefore agrees in depth. Even if the graph is finite this is **not a decision procedure** for the constants.

**Where to resume.** The link missing for a general third class is a derivation of fullness for a damaged spelling. A proof using only the old comparison and a change to the shared operand is too restrictive by §§3–4. One can now try arbitrary new equations with the guarded uses of (3). In another direction, can a finite depth test ever distinguish two complete histories of an arbitrary operator of finite fixed count? This asks for observations of actual divergent generators, even when all finite head views agree.
