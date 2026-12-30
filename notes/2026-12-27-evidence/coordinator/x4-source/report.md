# x4-source to C0 · 26 December 2026

**Verdict: UNKNOWN for the finite-system implication.** I found a primary theorem giving an exact sufficient condition for coincidence without a uniform λ-term selector. I found no source deriving that condition from a finite nonsingleton count. The new condition concerns *one and the same* family of comparisons, not each row's separate ability to produce infinitely many instances. The proof below also gives a specific adverse input for any proposed family.

## Target and conditional result

Base 2d6fe3160a8816a06a16f183d0a870122a509a89. Grant LA's reduction. Let n≥2 be least among systems vᵢ =β λyᵢ.Gᵢ(v,yᵢ) with 1 < k < ∞ closed β-tuples, allowing k to change. Each prefix has independent finite length including zero. The bodies are openly root-active. Let Rᵢ be the β-saturated set of **whole body** instances Gᵢσ for all closed simultaneous fillings of row and local names. These sets are uniformly computably enumerable (c.e.) by finite syntax and finite β proofs. Open coincidences can be closed by common further substitution. We need some i≠j with Rᵢ∩Rⱼ nonempty. This suffices for LA's merger. A shared observation, context image or subterm does not suffice.

**Source.** Barendregt and Terwijn, [Fixed point theorems for precomplete numberings, pp. 3-4](https://www.math.ru.nl/~terwijn/publications/fixthm-addition.pdf#page=3), closed λ example and footnote 2, then [Theorem 3.3, p. 4](https://www.math.ru.nl/~terwijn/publications/fixthm-addition.pdf#page=4). For an effective precomplete numbering γ of closed terms modulo β, there is total computable f with φₑ(f(e)) ∼γ f(e) whenever that computation halts. Precompleteness already holds in pure β. Equating unsolvables is unnecessary. The numbering can use E applied to numerals. To get an index of a given closed output, enumerate equality proofs against these representatives.

**Derived test.** Fix an effective list of columns Tᵧ. Each takes a closed term x to a closed term, respecting β in x. A binary λ-term T(x,y) with y ranging over closed spellings suffices. External computable transformations respecting β in x also work. Suppose

    ∀ closed x, ∃ y,x',i≠j    Tᵧ(x) ∈ Rᵢ  and  Tᵧ(x') ∈ Rⱼ.            (*)

Neither the chosen column nor the two indices need be fixed in advance. No effective or β-respecting choice of the witnesses is assumed.

On input m dovetail all the displayed witnesses and both β proofs for x representing γ(m). Return an index of x' at first success. Let e index this partial procedure. At m=f(e), a success gives x'=β x. Congruence in the first slot yields Gᵢσ =β Tᵧ(x) =β Tᵧ(x') =β Gⱼτ. The stored fillings are the requested witnesses. Hence (*) suffices. In fact success only at the one computable input f(e) suffices. Theorem 3.3 guarantees no termination there. Under disjointness the resulting x blocks every column: whenever Tᵧ(x) hits a row, **every** row hit anywhere in that column has that same index. A bounded search cannot certify this failure.

An immediate corollary for one T hitting two different disjoint rows at a,b: its outputs outside the union cannot be covered by any β-saturated c.e. set W missing T(a). Otherwise at the diagonal input search for W membership or a row hit. Return a for W, b for the row of T(a), and a for any other row. Each successful branch contradicts equality at the diagonal. In particular finitely many exceptional output classes cannot suffice. This strengthens the finite-exception argument, which also follows by collapsing disjoint row ranges via [Statman and Barendregt, Theorem 1.5(i), p. 2](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2) and applying the [β range property, MPSS p. 2](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=2). The collapse realizes equality of images, not Boolean tags.

**First failed implication.** Finite k bounds fixed tuples. It gives no bound here on the other outputs of T and no demonstrated way to supply (*) at the diagonal input. LA's section and frozen-row results enumerate alternatives within a row. They do not place a second index in the same column at a changed input. Taking T constant at a common instance would assume the goal. For a literal λ-term column, testing x=Ω I is already severe: if Tᵧ(Ω I) is active, Tᵧ(z) must be openly active. A variable display becomes Ω I, and a lambda or permanent application display persists (a zero operator stays zero under substitution of a closed zero by projection). Another row hit in that column would already give LA a common active pattern. This is a reason to test external β-respecting transformations, where this open-pattern shortcut is unavailable.

## Strongest adverse check

LA's example has Eₘ=λd z₁…zₘ.d d z₁…zₘ, C₁(t)=E₁ E₁ t and C₂(u)=E₂ E₂ I u. Both payloads can be pairs of both rows. Here is a direct disjointness check independent of numerical clock tests. All reducts of the first are V t' with V ::= E₁ E₁ | λb.V b. For the second all are Q(I) u', using fresh binders and the simultaneous grammar

    P ::= E₂ E₂ | λa.Q(a)
    Q(s) ::= P s | λb.Q(s) b.

The grammars are closed under internal reduction for s a variable or I. Developing E₂ E₂ gives λa.λb.E₂ E₂ a b, firing P on s gives Q(s), and firing a wrapper passes the last argument unchanged. Induction on steps gives the stated forms. Every second operator contains a literal E₂ and no first operator can contain one. Its normal abstractions are confined to E₁ and its subterms, since each wrapper contains a redex. Confluence excludes equality for any separate fillings. Both bodies are active and give the same unsolvable head observations. LA reports infinitely many full solutions, so this falsifies omission of the finite-count premise only.

For fixed instances A,B of the two rows, the tempting column T(x)=x A B hits both on Church selectors. At x=Ω it always has a permanent outer application, even if the payloads vary by column. Thus it fails (*) directly. Infinitely many choices per row do not repair this test.

## Five source checks and limits

1. [Intrigila and Biasone, p. 595 abstract](https://doi.org/10.1017/S0960129500003091) needs a normal fixed point. Its publisher citation panel lists Intrigila-Statman and MPSS. [MPSS Definition 2.2, p. 7](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7) distinguishes all from closed points. Lemma 3.2 and Theorem 3.6, pp. 11-12, use fresh variables and open points. Proposition 4.4, p. 14, needs a zero *operator*, not merely an active body under abstraction. Theorem 4.7, p. 17, needs a recurrent zero fixed by that operator. No such input is given. The closed tuple count includes all divergent classes.
2. [Endrullis and de Vrijer, Theorems 22-23, pp. 11-12](https://joerg.endrullis.de/assets/papers/lambda-reduction-under-substitution-2008.pdf#page=11) require genuinely open constant lines in one context, or give control per exposed hole. The quantifiers for realizing one hole do not realize an arbitrary joint target or match two prefixes. [Statman and Barendregt, Theorem 1.12 and Proposition 1.13, pp. 5-6](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=5) distinguish Böhm-tree equality from the false closed-input β constancy conclusion. (*) uses neither conclusion.
3. Range and precompleteness give the conditional result above. Statman and Barendregt, pp. 3-4, Propositions 1.8-1.9, also caution against assuming an extensional selector from pointwise existence or a λ-representative for every computable morphism. The search for x' needs neither.
4. Searches for semiseparation, genericity, unification of unsolvables and universal substitution led to [Light Genericity, introduction](https://doi.org/10.1007/978-3-031-57231-9_2) on preservation of observable outcomes and [Lambda Galore, §6.1](https://doi.org/10.1007/978-3-032-22730-0_13) on separating fixed point operators in sensible models. Neither supplies β-equality of whole active instances. C004's finite observation hypothesis fails on the control.
5. [Spies and Forster, abstract, p. 1](https://people.mpi-sws.org/~spies/assets/papers/SpiesForster_2019_UndecidabilityHOU.pdf#page=1) formalize undecidability in simply typed β, excluding these divergent rows. [Peng, v1, Theorems 1.1-1.3, pp. 1-2, formalization table p. 23](https://hexagonmath.org/pdf/2612.01327v1) concerns generator words or exposing an arbitrary term as an erased operand. Neither gives the requested whole instances. C022 illustrates the separate risk of counting only generator outputs.

Coverage includes title and citation searches, author PDFs, publisher pages and web-indexed Lean, Coq, GitHub and Hexagon results. No exhaustive citation index or independent replay of external formalizations. Intrigila-Biasone full proof and Barendregt 1993 repository PDF unavailable here (403 for latter). No inference of priority or impossibility. No formal claim. No Lean tests, builds, random trials or census. Theorem applications and the grammar check are ordinary arguments.

**Next falsifier for C0.** Given a proposed computable family, check congruence in x first. Then try the diagonal x above. A positive finite β witness at that one input suffices. The family must be motivated independently of an assumed coincidence. No further variant started.

## Recheck

Read pinned paths with git show and git grep. HEAD and origin/main matched the base, HEAD:formal 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7, git status --porcelain -- formal empty. C0 screened overlap. Commands from root, D the assigned C0/x4-source directory. Public PDFs streamed only. Python 3.12.5, Poppler 26.06.0, Tesseract 5.4.1.

    git rev-parse HEAD origin/main HEAD:formal
    shasum -a 256 "$D/../xlog.md" sources/README.md "$D/../../LA/report.md" notes/resolution/root-cover.md
    curl -LsS --max-time 12 https://www.math.ru.nl/~terwijn/publications/fixthm-addition.pdf | pdftotext -layout -f 3 -l 4 - -
    curl -LsS --max-time 12 https://www.cs.ru.nl/~henk/1999StatmanBar.pdf | pdftoppm -f 5 -l 5 -singlefile -scale-to 1800 -png - | tesseract stdin stdout
    curl -fLsS --max-time 12 "$url" | python3.12 -B -c 'import sys,hashlib;print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())'

SHA-256, inputs rechecked unchanged

    d14ee97211f1b7256bc54d96285ce002fed3ffb29b1ad86a5f7e7fede99a9931  C0/xlog.md
    a974c324cd6cd1cd13e46bc9bcac00d26b1dbd6b6c8f38a9bfcafaf721788302  sources/README.md
    a75f10dab1a5f1715aea987d9640bea3a5ded3c2851444ddb0c89351b759394f  LA/report.md
    72c7926b09ce950322687db9f7a01aad6841fa3c5a38414b6051563e1ac3ae0a  notes/resolution/root-cover.md
    a3bddb9ecabd6305b590bb02261fbf48d71ad95426e296a515bd25c0919769d0  C0/x4-source/checkpoint.md
    f63b1b50de04afe580baf9cd8ac69bbd43e39e5c6567b25c5228fc1ed445d7c7  Barendregt-Terwijn
    cf917e82ece714be482053eacaf96df7c2104477bb435b2e145d2480b171ff5b  Statman-Barendregt
    c4a1b91ea64ce6babae559ab1516af1c5157c30bd555ce8c61715cf41405df35  Endrullis-de Vrijer
    150852c0dbbb108ec744f7a7fee35cf8d9c030690cd7c597387abff7847ba72b  MPSS
    990d1f7bac5f591527524ddb4b091c4d9400158a80b9d50ddc94edefc63ff281  Peng v1

Released x4-source to C0. Retain nothing. Only checkpoint.md and report.md written here. No public activity or repository changes.
