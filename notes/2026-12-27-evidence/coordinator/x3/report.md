# C0 / x3 | The two fixed classes of MPSS §5 in pure β

**Verdict.** Witness-only reflection fails to transfer the count. For the very same closed operator Ξ in MPSS Corollary 5.3, the closed β fixed set is countably infinite. Among actual β solutions the fibre over I contains exactly [I]β. The fibre over Ω contains countably infinitely many classes, including a separated sequence with identical finite head observations. Replacing the source's Ω by any genuine solution in its fibre repairs the lower bound but never the upper bound. This decides the assigned example, not Q001.

## Source and first failed implication

[Manzonetto, Polonsky, Saurin and Simonsen, author PDF §5](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=19), pp. 19–22, Lemma 5.1, Proposition 5.2, Corollary 5.3. Verified against the PDF hash in sources/README.md. Write K = λa b.a, I = λx.x, Ω = (λx.x x)(λx.x x). Application associates left. The source uses

    Ξ = λx y.x (x (K y)) Ω.

Use any consistent sensible λ-theory T from the corollary. It extends β and equates all unsolvables. Take the natural map on closed classes. All counts in the rest of the report concern finite closed terms, with β alone unless T is specified.

1. **Forward preservation passes.** Ξ M =β M implies Ξ M =T M. The source gives exactly the two possibilities [I]T and [Ω]T. The quotient separates I and Ω, so equality reflection restricted to that two-element list holds. This comparison alone does not involve Ξ Ω.
2. **Lemma 5.1 fails to lift.** Ξ Ω reduces to λy.Ω (Ω (K y)) Ω. This is unsolvable, so the source identifies it with Ω. That is the first extra equality. Every reduct of the displayed abstraction remains an abstraction. Every reduct of Ω is literally Ω. Confluence precludes β equality. In contrast Ξ I reduces to I. Thus even the literal lower-bound list needs repair.
3. **Proposition 5.2 can be sharpened here for β solutions.** The direct calculation below shows that each solvable closed β solution is β-equal to I. The unsolvable ones are all T-equal to Ω and none is T-equal to I by the corollary's separation.
4. **Exhaustion fails after repair.** Use I and U₀ below. They are genuine solutions, T-distinct, and equality on them reflects to β. Even reflection on the enlarged list containing their Ξ images holds since each image is β-equal to its input. But U₁ is an actual closed escape. The missing implication is that every closed M with Ξ M =β M and M =T U₀ must satisfy M =β U₀. Infinitely many Uᵢ disprove it. The entire inverse image among solutions is relevant, not just the two selected representatives.

## An explicit infinite bottom fibre

For i ≥ 0 let tᵢ be λx followed by the body x at i=0, iterating the operation N ↦ x N on that body i times. These are distinct closed normal forms, beginning with I and λx.x x. Use fresh binders and put

    Dᵢ = λs a y.s s tᵢ (s s tᵢ (λb.y)) Ω
    Uᵢ = Dᵢ Dᵢ tᵢ.

The dummy a is unused. Two head contractions of Uᵢ give λy.Uᵢ (Uᵢ (λb.y)) Ω. The same term follows from Ξ Uᵢ by contracting its outer application and K y. No η is used.

**Arbitrary-reduction invariant.** Fix i. In any surrounding variable context use the following finite grammar, with X any term there. Under λ the context is extended as usual. The displayed Dᵢ and tᵢ are always closed copies.

    P ::= Dᵢ Dᵢ  |  λa.R
    R ::= P tᵢ   |  λy.H
    H ::= R X    |  H X

Every Uᵢ is an R. Each category is stable under arbitrary capture-avoiding substitution for free variables by structural induction. The only unconstrained positions are the X slots. Each category is also stable under one full β step, as follows.

- A step inside Dᵢ can only stutter at Ω. At the root Dᵢ Dᵢ contracts to λa.λy.Uᵢ (Uᵢ (λb.y)) Ω, a P since the inner application spine is an H.
- At P tᵢ a root step substitutes tᵢ into an R, yielding R. There is no step in tᵢ. At R X a root step substitutes X into an H, yielding H. The left child of H X is an application, so that case has no root step.
- Internal steps use induction in the grammar child, including reductions below either binder, or the absence of constraints in X. This covers unfolding in a function before its argument is supplied.

Read **the first three consecutive abstractions** encountered by descending through λ bodies and left application children, stopping at the start of the first such triple. In P, R or H this always returns Dᵢ up to α. Indeed the only consecutive grammar binders before reaching the left Dᵢ of Dᵢ Dᵢ are at most the two in λa.λy.H, and H is an application. Every descent ends at the base P production, since the trees are finite. The test never enters an arbitrary X. Thus a common reduct at i and j would yield identical Dᵢ and Dⱼ, forcing tᵢ=tⱼ and i=j. Confluence proves separation.

The head path still meets the redex Dᵢ Dᵢ in every reduct. There is no variable head after the initial binders, so no Uᵢ has a head normal form. All have Böhm tree ⊥. Even the project's finer finite views agree. Each can expose one λ, followed by an H that cannot expose another λ or a variable head, hence the only views are a hole and a λ over a hole. In particular U₀ and U₁ are divergent, indistinguishable by these tests and identified by every such T. Neither is β-equal to Ω (they reach abstractions) or I (normal). Countability of finite syntax gives the matching upper bound even allowing arbitrary further escapes.

## The other fibre, checked directly

Let closed M be solvable and Ξ M =β M. Take its head normal form

    λx₀ … xₖ.xⱼ M₁ … Mₘ,      0 ≤ j ≤ k.

For fresh y compare M y with M (M (K y)) Ω. Once a variable head is exposed, the number of initial binders and the length of its argument spine are invariant under further reductions. By confluence the two displays must agree on both. The left side has k binders. If j=1 the right has head Ω after the remaining k−1 binders and no head normal form. If j≥2 it has only k−1 binders and a variable head. Thus j=0.

For j=0 write N=M (K y). If m=0, N reduces to k binders followed by λb.y. For k≥1 the right side exposes k−1 binders followed by N, hence 2k in total, impossible. At k=m=0 we get I. For m>0, N exposes k binders followed by y with m−1 arguments, since K y discards the first. At k=0 the right side applies N to m arguments and Ω, giving 2m arguments at y instead of m. At k≥1 it exposes k−1 binders and applies N to m arguments. If m>k there are only k−1 binders. If m≤k the spine at y still has m−1 arguments, one too few. This exhausts the closed solvable cases independently of the quotient proof.

## Comparison and scope

GP, parent-hom/result.md §§1–3, shows large fibres at specified centres of strict theories and separation under observers. It explicitly does not make those inputs fixed. Here the centre is the source's Ω class and each displayed term solves this very equation. Erasure-counts §1 also separates an observational count from a β count, with different tests and operators. Guarded-representations §1 has hypotheses about observations of particular prepared installations. None is needed here. C004's normal-point result would already give infinitude after finding one solution different from I. The explicit reduction invariant instead places infinitely many particular solutions inside a single listed fibre.

One concrete attempt, decisive. No bounded search, random seeds or numerical cutoffs. No unproved implication remains for the requested operator's count. For any proposed different transfer the next falsifier is to try two distinct actual β solutions in one listed fibre after repairing the representatives. A positive proof needs uniqueness on the fixed part of each fibre or a separate complete classification. No conclusion about arbitrary other operators follows.

## Checks and release

- Pinned HEAD and origin/main 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Read using git show REV:path and git diff against the prior base for unchanged instructions and records. git status --porcelain -- formal .exploration-mode was empty. Git 2.50.1 (Apple Git-155).
- Private directory X=swarm/C0/x3. Input SHA-256 verified by shasum -a 256. Repository sources/README.md a974c324cd6cd1cd13e46bc9bcac00d26b1dbd6b6c8f38a9bfcafaf721788302, notes/resolution/erasure-counts.md 2fd2d6a6c3f1078e0a17ff9c0bf4a7b01477a19d382aacf5663d3e5f4b8c14ad, notes/resolution/guarded-representations.md 04b8408f83f2790e1be86f11c252d508421743c975937e6d54546f03709dab37, related/parent-hom/result.md 9ccaebd538b7b42d404af416446d3512097db1cbef7e94b1031711eb65173f3a.
- Direct author PDF retrieval succeeded after the web reader could not open it. Commands from X follow. pdftotext version 26.06.0, Python 3.12.5.

```sh
curl -fsSL --max-time 25 https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf -o MPSS.pdf
pdftotext -layout -f 19 -l 23 MPSS.pdf MPSS19-23.txt
python3.12 -B ../../lean-slot.py < Xi.lean > lean.log 2>&1
shasum -a 256 checkpoint.md MPSS.pdf MPSS19-23.txt Xi.lean lean.log
```

- PASS one slot run. The helper checked the formal tree and ran LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/ with v4.33.1. FrontierResearch.X3.solves proves ∀ i : Nat, Fixed xi (u i). sourceBottom proves ¬ Fixed xi omegaTerm. Both list propext and Quot.sound. sourceI proves Fixed xi ident with no axioms. No quotient premises enter. Read back Fixed as β-conversion from application to the input, the tag definition, the literal xi, its contracted body, and Factor.omegaControl. The grammar, separation, observational and solvable-case proofs are ordinary arguments. No full build or repository checks run.
- SHA-256 checkpoint.md acd9b515ddf7ad499c4838f4a1ff257cc6fa11934cc175e4da0372fecfdafa77, MPSS.pdf 150852c0dbbb108ec744f7a7fee35cf8d9c030690cd7c597387abff7847ba72b, MPSS19-23.txt 277e8febad1288aed8d01ee70d06e6d47ff91ee55366b0793faeda8bc93939e2, Xi.lean 85036c7af16ec2c92ccb0b66e7d5ac348a3d6cdab0ac72f94d69a229b81e2e23, lean.log 88bf1ee81e32e4532ce05d956968253135c4c67dda5bccb19f314e8a76c757bb, compiled FrontierResearch/Bohm.olean 44641c69e943205eac4535238a02a3564769db66c1fa22010853501c34ee7729.
- Local only. No repository edits, branch changes, public writes or publication. Released x3 to C0 alone, no paths retained.
