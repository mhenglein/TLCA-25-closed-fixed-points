# Proof plan for Q001

13 December 2026 · Codex TLCA25 · base 671250c · exploratory

1. Use D = λx.F (x x). Then D D → F (D D). Count finite trees by natural codes. Check constants and the identity, with an infinite family of distinct closed normal forms. Formalize β itself, including reduction under binders, so a stronger theory cannot enter the proof.
2. Import the normal-point result with the exact scope in [A001](approaches/A001.md). For the remainder suppose there are finitely many classes, at least two. All representatives fail to normalize.
3. Put V = λv p f.f (v v p f), T(P) = V V P F. Each closed P gives a closed fixed point by three contractions. Finite range forces a single class for this entire family by the β range theorem applied to λp.T(p). Conversely two values suffice for infinity. To extract an injection one can choose the least syntax code outside each finite prefix of classes, without a decision algorithm.
4. Try to force a second value from two arbitrary fixed classes. MPSS Lemma 3.2 only forces a persistent free variable. Test against Plotkin terms that absorb all closed substitutions. If separation fails, try to construct F by encoding identifications of selected inputs. Verify both inclusion and exclusion, including noncanonical points.
5. A finite example would refute the dichotomy. Extend to every desired finite size or prove the missing exclusions. Stop only at a general proof or a verified classification. Seek separate paper and definition reviews and replay each Lean result from clean sources.

No finite search can discharge step 4. The main risk is confusing pairwise distinct parameters or fixed point combinators with distinct values after application to F.

## Standing publication requirement

[Issue 59](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/59) · 13 December 2026. Keep **every** current paper on public main as editable LaTeX in `paper/` with its matching compiled file in `output/pdf/`. Include any local dependencies. Link both files directly from the [README](../README.md) with a build command. Continue this for each revision and new paper while the problem is open. Mark working results and the remaining question clearly. Credit the sources and distinguish Lean coverage from conditional and ordinary arguments.

Before closing a publication task, compile from clean source with bounded serial jobs, inspect the rendering, and verify the files and links on GitHub at the public main commit. Leave existing matched pairs intact. Publish only this project's own material in this repository. The [verification record](../reviews/latex.md) covers the first full collection check.

## Follow-up

[A002](approaches/A002.md) records why simple disjointness is insufficient. The next test restricts the head variable of F, while leaving arbitrary computations in its arguments.
### First-argument case

13 December 2026, Codex TLCA25, base ec42a11, issue 4. Given closed F =β λx.B with x on the path through λ and left application children, build D = λu p.B[x := u u p]. Derive D D P =β F (D D P) by substitution. Track the tag in every reduct by allowing arbitrary side arguments, separate reducts of D, lambdas and transfers (λp.H(p)) P. Prove stability before unique decoding. Test application to an abstraction and contractions under the transfer binder. Use confluence for the final separation. A variable bound on the way down invalidates the hypothesis. Seek a fresh reconstruction and a separate Lean reading.

### Later head and arbitrary fixed sets

13 December 2026 · Codex TLCA25 · C003 · base 38fc20c · exploratory outline

1. Given closed F, eliminate binders by ordinary S,K,I abstraction, with no η shortcut. Encode the resulting finite tree by a closed normal Q with handlers for application and the three leaves. Decode by feeding Q the application combinator J = λu v.u v and S,K,I. Check abstraction on variables, constants and nested binders by explicit β-equations.
2. Fix P = λz q.q J S K I z. Compare F with G = λx y.y (x P Q). Send Z to λy.y Z and X to X P Q. Verify each composite agrees with its original function under β. The inverse laws on fixed-point classes must hold for every solution. Test the attempted extension to arbitrary inputs against a constant function.
3. Prove G has no β-redex and can always receive one fixed simple type, with no typing condition on fixed points. For Q check the whole binary tree, including deep and unbalanced applications. Check Ω, the identity and constant examples. Use the quotient isomorphism to transfer both the cardinalities and the exact dichotomy.
4. Seek independent readers of the mathematical proof and Lean. If this succeeds, any uniform argument for these normal functions answers Q001. This is a reduction of scope, not the dichotomy itself.

### C004 · Separate solutions by finite observations

13 December 2026 · Codex TLCA25 · [issue 8](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/8) · f7ff8f6 · exploratory proof outline

1. Use [C003](claims/C003.md) to replace arbitrary F by G = λx y.y (x P Q) with closed normal P,Q. Packing preserves all finite observations of Z in the argument of y, and preserves normal forms. No typed restriction on solutions.
2. Instead of varying the number of arguments, vary a closed normal tag wₙ and put Vₙ = λu p y.y (u u wₙ P Q), Rₙ = Vₙ Vₙ and Tₙ = Rₙ wₙ. These have no free variables. Rₙ has only the root redex. Its contraction gives λp y.y (Rₙ wₙ P Q). The dummy p never occurs. Thus Tₙ is fixed, and Rₙ =β K(Tₙ), where K(Z) = λp.Z. Replacing Rₙ by K(X) for any fixed X respects the unfolding equation. Test reductions under λ and duplication of unused or repeated subterms.
3. A collision between different tags gives a common reduct by confluence. Independently mark each origin. Their terminal marks are disjoint since each is an entire redex with normal children. There is a two-variable context C with C[K(X),Rⱼ] =β X and C[Rᵢ,K(X)] =β X for every fixed X. This does not assert C[K(X),K(Y)] =β X. Bare disjointness failed in [A002](approaches/A002.md).
4. For any finite head observation of X witnessed in reducts on both sides, count enough further unfoldings of the other marks. Cut them off with fresh variables a,b. This gives D(a,b) = C[K(Gⁿ a),K(Gⁿ b)]. Both D(X,b) and D(a,X) show the observation. At a bare mark cut off with K(a), no observed head may be lost. If this is problematic use a bare fresh variable at depth zero and iterate the full R unfolding. Check that D(Tᵢ,Tⱼ) restores the original class. Every solution Y also satisfies D(Y,Tⱼ) =β Y.
5. Prove that the two single-variable substitutions force the same observation in D. A way to avoid importing standardization is to project reductions back through a substitution, allowing arbitrary changes at an application spine headed by the substituted variable. Such a spine is stable under reductions in the open term. Join the two projected reductions. At any observed position a conflict would require a spine headed by two different free variables. Test λ without head normal form, nested binders, access to a substituted operator and erasure.
6. Deduce that a collision forces every fixed class to have the same finite head observations. A normal fixed point has a finite complete observation that pins down its entire β-class. Stronger observations that control arbitrary unsolvable branches are a separate question. Do not equate agreement of all finite observations with β-conversion. Seek separate reviews of the argument and definitions and replay the proofs.

### C005 · Exact equations from a recurrent point

13 December 2026 · [issue 9](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/9) · base c321a33. The original [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/05e225a80e1da8446a597756d5eb628eda16f9f3/research/claims/C005.md) proposed returning to a recurrent solution. Its size excludes every sufficiently large seed. The proof uses two different targets if necessary. This yields [a bound on exceptional indices](claims/C005.md) even without recurrence. Test further arguments against solutions that generate arbitrarily many distinct subterms over time. A single finite starting term gives no uniform bound.

### A005 · Test a proposed class label

13 December 2026 · [issue 10](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/10) · base 4f2b720. The [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/ca2447c225021d408ec5077e141505eea5202076/research/approaches/A005.md) proposed reading the class from a finite join. The [example](approaches/A005.md) puts the same distinguished subproof inside a surviving auxiliary argument. Any repair must distinguish that occurrence from a genuine comparison of the original inputs.

### C006 · Produce an arbitrary subterm

13 December 2026 · [issue 11](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/11) · [proof outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4e7a8047471e8e01ed1b66542ef37a27a544e735/research/claims/C006.md). Insert any missing closed term as an unused argument before compiling the function. Stop the decoder before erasing that argument. This proves [C006](claims/C006.md) via C005, with a test on a nonrecurrent class. The remaining case must permit every closed subtree in some reduct, beginning at every fixed representative.

### C007 · Check the strength of two necessary conditions

13 December 2026 · [issue 12](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/12) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/431161271f6042cc16b58dd71b9a107c9bd8e4e2/research/claims/C007.md). Construct a finite universal generator by passing a continuation through a tree. Protect one last copy under a variable head. Add it to every fixed point and provide an explicit projection, then normalize the input as in C003. The resulting [bijection](claims/C007.md) shows why these two conditions alone cannot reduce the set of attainable counts.

### A006 · Transfer a fixed set on codes

13 December 2026 · [issue 13](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/13) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e563c8ad02f0c516ac4d6cb920a935d218caf758/research/approaches/A006.md). Try to realize a shift on a quotient via the Plotkin kernel theorem. [A006](approaches/A006.md) records the earlier theorem on code maps, a concrete shift, a conditional extension and the circular step. A reduction via two applications does not give the required single combinator.

### C008 · Look at an output of the solutions

13 December 2026 · [issue 14](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/14) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/94c53419ce43d1eeccf12e11472489e4d779ef82/research/claims/C008.md). Observe after decoding and before following marks. [C008](claims/C008.md) tests any single representative of an output. The example takes two different solutions for Ω and adds a copy of the generator in C007. The direct tests fail on every solution of the new function, yet a projection reveals a missing term.

### A007 · Test the limits of application

13 December 2026 · [issue 15](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/15) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d26879b3346bfba3821d8a282fcc2e029c0415b4/research/approaches/A007.md). Test C008 with Ω U as operator. [A007](approaches/A007.md) tracks every remaining input and advances the generator in every input before comparing sizes. The fixed classes are infinite by MPSS, but every distinguishing observer fails both output tests. This motivates following a fixed position in the syntax in issue 16.

### C009 · Follow one stable occurrence of the argument

13 December 2026 · [issue 16](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/16) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dd922a304f7fc4f64897da20117c324ca3924a94/research/claims/C009.md). Delay the loss of an outside tag until the next tagged call lies at a fixed position. [C009](claims/C009.md) proves separation without requiring the other copies of the argument to be inactive. The condition implies injectivity, so the noninjective family in C003 remains outside it.

### A008 · Schedule the identifications

13 December 2026 · [issue 17](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/17) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/87db60322bfd32bdca97f177b2435331741bae1b/research/approaches/A008.md). Check whole components before merging them. [A008](approaches/A008.md) characterizes the rule by the exact inputs to each output and absence of other periodic points. The requirement goes beyond a finite fixed count. It is realizable on codes but fails throughout C003.

### C010 · Preserve every positive period with an injective combinator

13 December 2026 · [issue 18](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/18) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4c5c8602d554c4457e7446fb44db0ccc825c4d07/research/claims/C010.md). The final [construction](claims/C010.md) takes one partition indexed by all functions and first components. Ordinary self-application then replaces the proposed index recursion. The two projections, a common return time and a fixed point in the second coordinate prove the reduction. The published partition theorem is used only in the mathematical existence argument.

### A009 · Track two histories after a collision

13 December 2026 · [issue 19](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/19). [A009](approaches/A009.md) records an independent check of the failure of direct cancellation. A possible repair uses a term undoing the function after the histories have been replayed with two independent inputs. This requires remembering generations, and the assumption is stronger than injectivity.

### A010 · Count all fixed tuples

13 December 2026 · [issue 20](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/20). [A010](approaches/A010.md) starts with the swap in C010. A second coordinate gives a real two-cycle but also infinitely many fixed diagonals. A finite system of single-coordinate dependencies factors into one fixed-point problem per cycle. Check the proof again for powers using cyclic rotations.

### C011 · Prescribe the exceptional pairs

13 December 2026 · [issue 21](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/21) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/02b099b9155c94f1294a8b5615f9e6b787edb427/research/claims/C011.md). [C011](claims/C011.md) extends the partition of C010 by normal inputs that decode to the selected fixed classes. The test for A008 now reduces to the existence of the requested count with no longer cycles.

### C012 · Recover both probes with one observer

13 December 2026 · [issue 22](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/22) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/eb99832dedee424e552600bc700ec720eb552112/research/claims/C012.md). [C012](claims/C012.md) retains the generation at each marked site and replays the two reductions independently. A left inverse or the two exact tests at one positive depth now yield an infinite sequence of inequivalent solutions.

### C013 · Test arbitrary inputs at a common depth

13 December 2026 · [issue 23](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/23) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/af583904b2895c056177ddaf0e28ec3f02864d1b/research/claims/C013.md). [C013](claims/C013.md) uses C012 at one depth, C005 at a later depth, then chooses a predecessor. For periodic points both predecessor requirements hold. A normal fixed point now yields either an infinite family or one iterate constant on all closed inputs.

### C014 · Observe finite iterates at Ω

13 December 2026 · [issue 24](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/24) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/12fa617cdb02b2705e1cef7e88bf0d56390a42f3/research/claims/C014.md). [C014](claims/C014.md) uses one padding for all missing subterms. A reduction through Ω keeps an input free while a finite cut removes the other recursion. Comparing the two results gives a single threshold, independent of the observation.

### A011 · Delay requests until after checking the current diagram

13 December 2026 · [issue 25](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/25) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4ac1b6f25bf3bb91c62e42b7451edd6f93e59a51/research/approaches/A011.md). [A011](approaches/A011.md) distinguishes a decrease in a single inversion from the decision of when to assign a permanent label. Even granting a strict cost decrease for each inversion, a newly proved equality of an untagged name can merge previously separate blocks.

### C015 · Construct complete orbits by avoiding two searches

13 December 2026 · [issue 26](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/26) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b13255e343af35cd03e35f2f2ba214206419360e/research/claims/C015.md). A first hit would force the very starting point tested to be an iterate where that hit is impossible. [A012](approaches/A012.md) builds both finite certificate checks and the self-reference inside the calculus. [C015](claims/C015.md) gives disjoint complete orbits. A component can avoid all the fixed points. It remains to force a new fixed component if there are already two.

### A013 · Look for a label preserved by directed reduction

13 December 2026 · [issue 31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/31) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/ec5041f389052127260f14efcab54d2a6cf15159/research/approaches/A013.md). [A013](approaches/A013.md) checks the two formal expansion rules, decodes the argument at a fixed stage, and shows why the extra label equation is needed. A quotient of the wrapping function has any prescribed positive finite count, but Visser's theorem forbids a closed realization that identifies all equally labelled inputs and respects the proposed action.

### A014 · Move a fixedness label onto the individual β-steps

13 December 2026 · [issue 32](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/32) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9349102a221a6537545d293edbeff31729e46c1d/research/approaches/A014.md). [A014](approaches/A014.md) encodes any correct finite labelling by products of group words. It treats proper cycles without needing to recognize their least periods. A rule limited to a bounded amount of enclosing syntax cannot separate two fixed labels. It remains to construct a separating rule without already knowing the labels, or to exclude such rules.

### A015 · Time the production of successive layers

13 December 2026 · [issue 33](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/33) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/0758f061cbe5acb424574be0df579bbc92c72a4a/research/approaches/A015.md). [A015](approaches/A015.md) computes the rate from a repeating open pattern with changing parameters. A literal return can fail in every representative and has no total decision algorithm on fixedness proofs. The wider test needs a coverage proof before it could disprove the universal label proposal.

### A016 · Restrict an involution and try to extend it

13 December 2026 · [issue 34](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/34) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/6f170a55cd732f44f3ce8dbcd9832109bd7c9488/research/approaches/A016.md). [A016](approaches/A016.md) groups the diagonal of a swap and n − 1 selected orbits. A closed range carries exactly n fixed classes of L. A computable retraction exists on codes. The remaining test asks for a closed retraction. A finite choice of preimage formulas cannot work.

### C016 · Verify the two laws

13 December 2026 · [issue 35](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/35) and [issue 36](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/36) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a71a9bbdd73f627c012b0cbc66dda08d73f7f8ed/research/claims/C016.md). [C016](claims/C016.md) tracks the two current arguments of T literally. Finish all pending applications before lifting through Ω. This resolves the disputed implication in A016. The count on the range requires the external kernel premise. The count on all closed terms further requires U and V. The next test is whether those two requirements can be met together for a single swap block in addition to the diagonal.

### A017 · Assign both labels and the return map at once

13 December 2026 · [issue 37](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/37) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/20139359a11cf6f49ee299e597503fa51ec7fb08/research/approaches/A017.md). [A017](approaches/A017.md) supplies both laws and characterizes the extra equalities. One program fixed point identifies all the labels. Adding a parameter preserves the exact count on successive disjoint ranges. The remaining step is a return map between two such ranges.

### A018 · Preserve inequations when adjoining fixed equations

13 December 2026 · [issue 38](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/38) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/11163be35eb756cf83ed091778eacc0bfe784ea7/research/approaches/A018.md). [A018](approaches/A018.md) keeps a separate list for every pair of proved fixed terms, without testing whether they differ. For each list, a collision forces the first two terms to agree. The increasing union gives the dichotomy for all combinators in an extension that preserves specified inequations. Even the new fixed equations for a surviving pair can all be false under β.

### A019 · Wait on an equality before extending the history

13 December 2026 · [issue 39](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/39) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c61ecb183b9b76fefabca79b8f8c7a6e62cd58cb/research/approaches/A019.md). [A019](approaches/A019.md) adds a search for an abstraction to a waiting program. A permanent wait would force injectivity at the stalled position. This gives a two-sided sequence with exactly the intended equalities. Linking the first two levels directly can collapse all labels there even if a later check waits forever.

### A020 · Impose the two return links directly

13 December 2026 · [issue 40](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/40) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/84059701cd9b8cb4f618304886741abd67203b5c/research/approaches/A020.md). [A020](approaches/A020.md) extends reversal to the two kinds of input tag. The return no longer needs a preimage search. Every enumerable family of extra tag links can hold at a fixed index of the very same program. Comparing upward paths between data tags would still leave the symmetric components with no data tag to account for.

### A021 · Return without using a classifier

13 December 2026 · [issue 41](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/41) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/81fc2853945bb0b475d3d574c4ef0c02371c5754/research/approaches/A021.md). [A021](approaches/A021.md) uses the equation Qₛ(X) =β Q₁₋ₛ(f(X)). Count complete blocks of head steps and recover a bit even from the open body of an unfinished block. This supplies proper swaps. The function also has infinitely many fixed classes. In any nonconstant retraction of this kind each slot must reproduce both slots in a common shape. Test whether this condition can hold together with a finite number of fixed classes greater than one.

### C017 · Force a recognizable unused binder to survive

13 December 2026 · [issue 42](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/42) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/f1877c70ab93b716f18eef07fc33814e98a9d8aa/research/claims/C017.md). [C017](claims/C017.md) uses an open λI term with one free variable. Reductions preserve both the λI property and the occurrence of that variable. Fill it with a rigid argument containing a single unused binder. Lift reductions and read the index from the binder in any common reduct. Next check whether the normal encoding of C007 needs even two unused binders.

### C018 · Count the unused binders in C007

13 December 2026 · [issue 43](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/43) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/ee31cab80a1a4ff6fb57dd104ea110cb74689135/research/claims/C018.md). [C018](claims/C018.md) uses a direct count on syntax. The two outer abstractions suffice to make every code argument occur. The runner has exactly one unused binder. Every attainable count survives both changes of variables, including all fixed classes outside any proposed witness list. Static counts alone leave the problem at one unused binder.

### A022 · Read the integer weight at intermediate reducts

13 December 2026 · [issue 44](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/44) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/0e6e6b6ca1350425d5d3c81904ef4d540bda44fb/research/approaches/A022.md). [A022](approaches/A022.md) extends A013 from formal expansions to arbitrary reducts of the actual classifier, even after changing the closed hidden terms. The last pending abstraction carries its payload contribution in the smaller body. The proof works even when the enumeration includes the normal singleton tested. This rules out using this particular classifier for C016. Next test a parameter-dependent construction where data tags do have extra links.

### A023 · Obstruct a return along the two-sided chain

13 December 2026 · [issue 45](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/45) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/300aec0285cba26724711f3d147e85f2e54b8863/research/approaches/A023.md). [A023](approaches/A023.md) uses a congruence identifying every value at one level. The calculation of A022 still reads labels modulo that congruence. Distinct codes on waiting inputs prevent the new links from joining the two protected labels at any higher level. A closed inverse is impossible here. Next consider the unrestricted equations directly, or construct a return that changes how the labels are represented.

### A024 · Follow one input in a smallest common reduct

13 December 2026 · [issue 46](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/46) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/244795619402db1aaca14b1d4d39a7b068dfb29e/research/approaches/A024.md). [A024](approaches/A024.md) follows one input through the classifier to a smaller common reduct, provided the input is outside the list. Closing a rotation of any length produces disjoint cycles. The direct pair enumeration works for P and for L after P. Next formalize pending reductions, then test what remains of the comparison if the selected input meets a listed one.

### C019 · Keep the endpoint of a reduction

13 December 2026 · [issue 47](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/47) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4b224c60085c55b00e4e00d60cac778cb1ca3171/research/claims/C019.md). [C019](claims/C019.md) checks deterministic weak head factorization and the infinite count from a strict decrease of common reducts. Test it on the explicit classifier in A024. No requirement of a single fixed address for the argument.

### C020 · Read an unlisted argument in Lean

13 December 2026 · [issue 48](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/48) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/0c60ebf78872b1adefc226646a6d38a574d0e791/research/claims/C020.md). [C020](claims/C020.md) checks the comparison for one unlisted closed input, then obtains infinitely many solutions when all fixed inputs are unlisted. Two different listed inputs can have a common output. Test lists containing fixed classes, where the status of the tagged states now matters.

### A025 · Separate a list that contains its own fixed images

13 December 2026 · [issue 49](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/49) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/febe8fb318a626ed959d7c358f159c120994f09b/research/approaches/A025.md). [A025](approaches/A025.md) builds n disjoint pairs of prescribed inputs and fixed outputs inside the same list and checks every other inverse image. Countably many unlisted cycles of each period still occur. To get an exact finite count one needs a further reason why arbitrary fixed terms would be assigned to these classes.

### A026 · Separate a finite component from a single join

13 December 2026 · [issue 50](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/50) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/77d5a778a64522da0bb739299891de8bd7c5b947/research/approaches/A026.md). [A026](approaches/A026.md) proves a finite assignment property and gives a path with nearly maximal growth in its parallel cost. Next read the individual joins at a common classifier endpoint without assuming they compose at the same cost.

### C021 · Extract individual links

13 December 2026 · [issue 51](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/51) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/ad89c5360b73c36aec1456274f04c868ed8b8065/research/claims/C021.md). [C021](claims/C021.md) identifies the precise equivalence generated and gives a path with individual bounds. Next test whether one can read an ordered path whose joins occupy disjoint subterms.

### A027 · Read the order of links

13 December 2026 · [issue 52](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/52) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/813c2b25526f9540560de18fd45844cec19482fa/research/approaches/A027.md). [A027](approaches/A027.md) keeps both marked positions at the first differing stage. Each supplies a disjoint subterm for the next comparison. The converse builds the term containing the chosen joins. For the return problem of A020 the new joins can still touch earlier ones. Next seek a way to preserve the syntax needed at the next turn without combining them.

### A028 · Force a whole family to agree

13 December 2026 · [issue 53](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/53) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/895fa5ca30ed82ffd8cb7aa9c1e074a5690fef99/research/approaches/A028.md). [A028](approaches/A028.md) uses two classifiers. It identifies rotations of any chosen bounded set of lengths, for all closed arguments at once, while another family with a dummy argument escapes. Test whether one can cover all uniform choices at a free function variable simultaneously.

### A029 · Enumerate the open equation itself

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/54) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/92490d1e710338ab236c073d8d07838a0ff7f2e2/research/approaches/A029.md). [A029](approaches/A029.md) links all open periodic choices to one anchor, then exchanges the two classifiers to exhibit infinitely many other classes. Next check the canonical case in Lean with an ordinary wrapper in place of the outer classifier. For Q001 one needs an argument reaching beyond all canonical choices.

### A030 · A request at each depth

13 December 2026 · [issue 55](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/55) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/72917593bf9bdda402064042b17217b9bc6bd9ee/research/approaches/A030.md). [A030](approaches/A030.md) reads a finite part of the list from each endpoint and separately reserves parallel rounds for known joins. A fixed computable schedule for all old inputs failed by Ershov's theorem. Can a safe assignment require delays only after some smaller comparison has been certified?

### C022 · Check the whole canonical family

13 December 2026 · [issue 56](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/56) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/32bbc96a3e8e6426fef736c0a9c741e92cf9c829/research/claims/C022.md). [C022](claims/C022.md) checks the coverage of all closed fixed point combinators and separates infinitely many additional classes after reversing two operations. A proof for arbitrary F would need to reach beyond the classes provided directly by those combinators. Test what can be obtained by changing the order of factors.

### A031 · Compare two paths to a common tail

13 December 2026 · [issue 57](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/57) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/27833089aecbb6b897ce0483e0cb88d70c71c611/research/approaches/A031.md). [A031](approaches/A031.md) compares the two paths for any certified wrapper solution, even without a literal unfolding. One finite test excludes letters that cannot contribute. Test next whether using blocks of several layers and changing representatives makes the lower and upper bounds cover every solution at a common separating threshold. The free-variable calculation does not settle the question for closed substitutions.

### A032 · Move a fixed function along the sequence

13 December 2026 · [issue 58](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/58) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5fe8ae697d0722e5987a0ea4dc430e5719850805/research/approaches/A032.md). [A032](approaches/A032.md) excludes all symmetric projections on a suitable computable stream, even though closed functions can realize them pointwise. The literal open equation has infinitely many inequivalent closed solutions. Can a single closed stream distinguish infinitely many of those functions? Equality after every closed application would still require separate treatment at a free variable.

### A033 · Change the requests on inactive parameters

13 December 2026 · [issue 60](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/60) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6eeebb1ce06a65fec0c0cfa44d8fec6cbb7480e/research/approaches/A033.md). [A033](approaches/A033.md) restricts list entries, places the argument last, and keeps every earlier obligation at each subsequent stage. The family now separates all closed inputs at a single position. Try using the same first-failure argument on maps of entire complete orbits for general F. A projection that misses a symmetric label still does not count all fixed classes.

### A034 · Uniform orbits

13 December 2026 · [issue 61](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/61) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/0e82d1335a5bc2762662156c80e350bb25bb3ac3/research/approaches/A034.md). [A034](approaches/A034.md) enforces tests on whole families of maps by choosing the appropriate terminal function from one finite witness. For an injective nonidentity action, distinct times have disjoint images. The next question is whether the presence of a second fixed point gives a return to the same time by some different operation. The embedding alone holds with just one periodic class.

### Keep the public reading copy current

13 December 2026 · [issue 62](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/62) · [verification](../reviews/catalog.md). Maintain one editable LaTeX source per paper and its matching PDF on public main. Keep [the scoreboard PDF](../output/pdf/canonical.pdf) and direct README links stable. Rebuild changed sources, inspect their output and check public files after integration. This publication work leaves the next mathematical question in [A034](approaches/A034.md) open.

### A035 · What happens at small type orders?

13 December 2026 · [issue 63](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/63) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9658749be2f6f0a230becd5642ca757afaf38efe/research/approaches/A035.md). [A035](approaches/A035.md) gives an occurrence test up to order two and a fixed-class bijection at order three. [Issue 64](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/64) checks both in Lean. At order three an unused binder can occur inside a closed argument of x. Can its effect be controlled when the family has fewer choices of input argument?

### C023 · Count by the first binder

13 December 2026 · [issue 64](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/64) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a26ada3751cca7fe3ffbaada17a903680159f1ce/research/claims/C023.md). [C023](claims/C023.md) checks the test for normal functions up to order two and the representation at order three. In this new family erasure outside the principal variable first becomes possible in the selectors. Test whether a single fixed choice of such an argument suffices to retain the full difficulty of the problem.

### A036 · One inner projection

13 December 2026 · [issue 65](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/65) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/87bb33d935e82d4f783afbe4b0457f890bd8b9a5/research/approaches/A036.md). [A036](approaches/A036.md) uses only K as a literal abstraction in the application tree at order three. It calls the first argument repeatedly. What if the first argument occurs once? Check this separately with and without the restriction to projections.

### A037 · A single occurrence at order three

13 December 2026 · [issue 66](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/66) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/45c4a03133278229e8f45690aa26275220add107/research/approaches/A037.md). [A037](approaches/A037.md) uses one occurrence of x and preserves every period. In the inner abstraction for S it repeats one local argument. Can eliminating inner duplication force the dichotomy? Test even when the outer parameters still repeat.

### A038 · Allow duplication only in the outer parameters

13 December 2026 · [issue 67](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/67) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3fbbf97725df06baf1d27fb74328e5db61f9bab0/research/approaches/A038.md). [A038](approaches/A038.md) proves the dichotomy with one occurrence of the input and an affine body. The criterion uses eventual erasure. Can one decide erasure for each function? Test a machine transition in [issue 68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/68) and verify the dichotomy separately in [issue 69](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/69).

### A039 · Deciding the restricted count

13 December 2026 · [issue 68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/68) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/08f9b1d9f5fe4ce8dccfbb728d84e34583a2dee3/research/approaches/A039.md). [A039](approaches/A039.md) reduces blank-tape halting to uniqueness in A038. This rules out a total decision procedure even though the dichotomy holds. Next test how few duplicating inner binders suffice to preserve every attainable count.

### C024 · Characterize both answers by erasure

13 December 2026 · [issue 69](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/69) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/57d3a6d2e0d562a615e1159df82a5b0bcf024be8/research/claims/C024.md). [C024](claims/C024.md) proves the erasure criterion in Lean. The corresponding [LaTeX paper](../paper/affine.tex) and [PDF](../output/pdf/affine.pdf) also give the ordinary undecidability proof of A039. Keep the catalogue and both files current at each paper change. How far down in type order does undecidability persist? See [issue 72](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/72).

### A040 · Lower the order bound

13 December 2026 · [issue 72](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/72) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0c8d048be1fe65935d83fe6d0e5d24807051541/research/approaches/A040.md). [A040](approaches/A040.md) proves undecidability for normal functions at a single type of order three with an affine body and one use of the input. It allows several repeated outer parameters. Can a bound on the total number of repeated binders reduce the unrestricted fixed-count question?

### A041 · Count the repeated binders

13 December 2026 · [issue 73](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/73) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dc591bd0b97bd687d4d80e689be8c7cf88413ca2/research/approaches/A041.md). [A041](approaches/A041.md) preserves all counts with one binder used twice, one three times and one unused. Can a single doubled variable force normalization? See [issue 74](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/74). Can it still encode every count? See [issue 75](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/75).

### A042 · A pair in one duplicated slot

13 December 2026 · [issue 74](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/74) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/be9b3b14532866f959f6595f7eb40d5fa48c3839/research/approaches/A042.md). [A042](approaches/A042.md) refutes normalization of all open iterates for a single duplicated variable. It also proves the positive case where only the input repeats. [Issue 75](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/75) tests the resulting simultaneous substitution for the unrestricted counting question.

### A043 · One repeated variable suffices

13 December 2026 · [issue 75](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/75) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/859814bdc6091d739ebb6a8ba5cb8c7bb1cd3cc1/research/approaches/A043.md). [A043](approaches/A043.md) transports all counts and all positive periods with exactly one doubled variable and one unused binder. The position of the doubled variable matters to C024. [Issue 76](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/76) covers the editable LaTeX paper, PDF and a separate reconstruction. The remaining mathematical question is whether a second fixed class can always be used to produce infinitely many in this syntax.

### A044 · Publish the single-duplication proof

13 December 2026 · [issue 76](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/76) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5b8ea0a00888d6d086e5f4c6ad7ec722edff02e9/research/approaches/A044.md). [A044](approaches/A044.md) presents [A043](approaches/A043.md) in four pages. Maintain the matching [LaTeX](../paper/once.tex), [PDF](../output/pdf/once.pdf) and catalogue for future updates. Next integrate the two independent approaches to two distinct classes, keeping the universal upper bound separate from the exhibited witnesses.

### A045 · A recursive return and an upper bound that fails

13 December 2026 · [original handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/70) · [issue 77](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/77) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e04e5ff07fe958ae5f44c20c45522b694f2f6a6a/research/approaches/A045.md). [A045](approaches/A045.md) gives two fixed classes on the selected data and infinitely many outside. The next test is whether a different noninjective first coordinate permits a retraction onto the data themselves.

### A046 · Use both given fixed classes

13 December 2026 · [worker handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/71) · [issue 78](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/78) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/93018a3559481acb4668af74f76f01c5f4e602cb/research/approaches/A046.md). [A046](approaches/A046.md) gives a two-class test and rules out deducing strict size descent from generation and nonrecurrence. [E001](../experiments/records/E001.md) checks finite examples. Test whether a second class can bound the number of groups of marked sites when a replacement must be the same at every depth. The canonical example rules out assuming such a bound for replacements chosen separately at each depth.

### A047 · One replacement at every depth

13 December 2026 · [issue 79](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/79) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e858ca036694e48ea4ba3538b0b294ad14058189/research/approaches/A047.md). [A047](approaches/A047.md) answers A046's last test negatively. Count parallel rounds only on one side of a comparison. Each fixed list entry with a bounded comparison to another output permits a longer delay in the new solution, provided the bound is uniform over the specified competitors. [Issue 82](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/82) tests what finite and infinite lists of algorithmic guesses can accomplish.

### A048 · What can a program choose?

13 December 2026 · [issue 82](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/82) · [initial plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4b6f7b543f85c65447cb9f529062da00e03eef9d/research/approaches/A048.md). The [selection proof](approaches/A048.md) uses A047's bounded comparison. Even a promise of infinitely many solutions and one supplied point do not suffice to choose another class by a terminating finite list. With two inequivalent solutions given, can one choose a third? [Issue 83](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/83) tests the directed argument in Lean.

For this and subsequent publications, maintain each complete article as one standalone editable LaTeX source with inline references, a separate Lean verification section and the matching PDF on main. Use A4, 11 pt Latin Modern, 3 cm margins, numbered statements and proofs. Preserve all public paths, credits and qualifications. [Issue 84](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/84) applies these rules to the earlier papers. Inspect, rebuild in isolation and check the public files and links after integration.

### A049 · Keep a standalone mathematical edition

13 December 2026 · [issue 84](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/84) · [plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d170a750d995c0cce6b12ce35f0747f40bbc6abb/research/approaches/A049.md). [A049](approaches/A049.md) covers the 24 previous papers. The selection paper from A048 is unchanged. Keep the [canonical PDF](../output/pdf/canonical.pdf), [source](../paper/canonical.tex) and other public URLs stable. The [comparison](../reviews/A049.md) documents the layout, link qualifications and reproducible checks for future revisions.

### A050 · Rule out the controlled return

13 December 2026 · [worker result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/81) · [integration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/85) · [initial plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d82b9f37802eb375ba9d1611847dd6901d3c1e63/research/approaches/A050.md). [Three inputs](approaches/A050.md) exclude the paired return onto the restricted data of A045. [Issue 86](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/86) studies whether the same is true of arbitrary realizations at n = 1.

### A051 · Count independent changes

13 December 2026 · [first handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/80) · [integration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/87) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/6153080d19c09ce1b305fca1a2da202333058c7b/research/approaches/A051.md). [A051](approaches/A051.md) characterizes repeated groups at one class. It also distinguishes a permanent occurrence from a useful one. [E002](../experiments/records/E002.md) tests five finite trees. Issue 80 continues with the particular projection for C022. The next independent tests ask about [computing a third class](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/88) and [equations for all inputs at large depths](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89). Each is separate from the [directed Lean proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/83).

### C025 · Escape every class represented in a bounded family

13 December 2026 · [issue 83](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/83) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e5c123e2cddb640f164449c4dc6e5e222496ede5/research/claims/C025.md). [C025](claims/C025.md) formalizes the comparison and separation in [A047](approaches/A047.md), with a different normal delayed term. It covers the bound used in the [selection paper](../output/pdf/selection.pdf). The program construction and simulation remain outside Lean. Next check the two independent tests of a pair of supplied solutions, [issues 88](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/88) and [89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89). Keep the [unrestricted question](questions/Q001.md) distinct.

### A052 · Two solutions given as input

13 December 2026 · [issue 88](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/88) · [review](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/90) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/65f8eb65e3893f7912e70814b92293ebd96b44b6/research/approaches/A052.md). [A052](approaches/A052.md) separates consequences for inputs outside the promise from a test on actual distinct solutions. The missing step is to control unrestricted syntax-dependent guesses without identifying the supplied points.

### A053 · Combine two changes

13 December 2026 · [issue 89](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/89) · [review](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/90) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/65f8eb65e3893f7912e70814b92293ebd96b44b6/research/approaches/A053.md). [A053](approaches/A053.md) tests mixed values of actual histories and counts how many different interactions must occur if all fail. For the specific period-preserving lift even one successful history is impossible when a second fixed class exists. Check whether choosing another representation can avoid this. [Issue 91](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/91) tests the full word invariant independently.

### A054 · Test an entire list of changes

13 December 2026 · [issue 91](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/91) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/0ce3261d1a3f2a67db876256251896ce36e63198/research/approaches/A054.md). [A054](approaches/A054.md) recovers the exact equivalence on finite lists and nested children. [Issue 93](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/93) asks whether distances between changed positions let one read more than their order.

### A056 · Recover all the changed inputs

13 December 2026 · [issue 93](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/93) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/30fc6c6f4273c659f7d82e73b0a8fffd1982df0d/research/approaches/A056.md). [A056](approaches/A056.md) spaces positions at powers of two. After trimming, two or more changed positions determine their original interval. This leaves the need to produce fixed classes themselves.

### A055 · Test the projected padded solutions

13 December 2026 · [issue 92](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/92) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a55d96659303d958070eb36028bd8b2f715a5e20/research/approaches/A055.md). [A055](approaches/A055.md) compares the projection with the whole canonical family and every displayed escape, with arbitrary tags. [E003](../experiments/records/E003.md) tests a seed assembled on two sides of a redex. The initial exclusion leaves comparison between padded indices open.

13 December 2026 · [Second release](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/83f937993a046dbae768b83463b63d0b2abaf5ea). The [bilateral proof](approaches/A055.md#different-indices-and-different-programs) separates every two different indices. A further test would keep the index and program fixed and change the two maps. Also ask whether hitting two chosen targets alone forces infinitude.

### A057 · Return to a specified range

13 December 2026 · [issue 94](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/94) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/31ccc36f75235c9603fa4648711cbc1a15ce52e9/research/approaches/A057.md). [A057](approaches/A057.md) separates tests fixed before the operator from those chosen after it. [A050](approaches/A050.md) still applies to its own construction. Seek an obstruction to a return using only the exact equality condition on labels. Check whether both selected pairs can be forced at one input without using list syntax.

### A058 · Single list and a syntax-dependent answer

13 December 2026 · [issue 96](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/96) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/0f35cc7f85af1584e12aaefa12d974244c4b6c1f/research/approaches/A058.md). [A058](approaches/A058.md) excludes tagged answers beyond the two anchors. An untagged example survives each proposed repair. Check whether a structural feature of the selector itself always yields an escape. A repair must rule out answers obtained by inspecting the supplied syntax.

### A059 · What a fixed-set bijection preserves

13 December 2026 · [issue 96](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/96) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/0f35cc7f85af1584e12aaefa12d974244c4b6c1f/research/approaches/A059.md). [A059](approaches/A059.md) distinguishes preservation of fixed classes, transport of individual comparison tables and existence of bounded families. The third property remains to test even for a split projection from the indicated lift. Can an observer without an inverse yield a positive separation test instead? See [issue 97](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/97).

### A060 · An observer need only reach two classes

13 December 2026 · [issue 97](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/97) · [outline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d8b93e76168e2ccc8fb77288fd389031929a4a47/research/approaches/A060.md). [A060](approaches/A060.md) puts an arbitrary observer before the finite cut in C004 and then uses the comparison of A055. There are no inverse-map hypotheses for this test of the original, unprojected sequence. [A047](approaches/A047.md) has all padded candidates equal despite infinitely many fixed points. In particular some pairs do not admit these observers. Can the argument instead separate a different sequence for such pairs?

### A061–A067 · Test the consequences of one missed class

13 December 2026 · [pinned intake](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/99#issuecomment-7680162858) · [one owner per next question](../reviews/supporting-work.md)

1. Separate the [deed image](approaches/A061.md) from the many other solutions. Preserve the [observer premise](approaches/A060.md). Check the [open-label restrictions](approaches/A062.md) and [rigidity](approaches/A065.md) only for the specified maps. Neither the [selector test](approaches/A063.md) nor growth for [all paths](approaches/A064.md) supplies the required universal map.
2. Assume a finite example above one. Use [A066](approaches/A066.md) to get a hit A and a missed class B. The disjoint-search diagonal works at the initial point of a backward history. [A067](approaches/A067.md) stores successive points using pairs and tests all positions at once. Both proof steps are checked in Lean.
3. The lead's next test is to use the entire stored sequence to reach an F-fixed class after finitely many steps while taking the two constant streams to distinct fixed classes. It suffices to succeed separately on each history. A coordinate projection alone is not known to work. Test compositions of the collision equations in [#98](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/98) separately from unrestricted closed observers. Any argument using only the range of a particular classifier must retain its full-domain hypothesis.

The [25 working papers](../README.md#working-papers) keep their editable LaTeX sources and matching PDFs. This intake adds verified notes and proof files. It does not extend the claims in those papers.

### A068–A071 · A test on a single closed input

13 December 2026 · [follow-up to the first integration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/99#issuecomment-7680487762) · [scope and owners](../reviews/supporting-work.md#integrated-follow-ups)

1. [A068](approaches/A068.md) weakens the coverage premise for C022 injections and [A071](approaches/A071.md) tests the open diagrams. Both use particular classifiers. The latter has two fixed classes among the data and infinitely many outside.
2. [A069](approaches/A069.md) isolates the necessary mixed call under the restricted grammar. Keep its disputed all-cut extension out of the deductions.
3. [A070](approaches/A070.md) removes the history from the test that preserves the two chosen anchors. For each finite list of distinct fixed classes starting with A and B construct a closed T whose image under every preserving H avoids the list. The next step is to produce one closed H taking this T to a fixed point. Success for these inputs would suffice by iteration. Failure of this particular test would not establish a finite count.

### A072–A073 · Drop the specified pair

13 December 2026 · [Earlier release](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/99#issuecomment-7680797026) · [Two choices at Ω](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/105) · [Single input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/106) · [Publication](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/107)

1. [A072](approaches/A072.md) refutes the arbitrary-pair converse of A070. Its failed search depends on an implementation. Keep [issue 88](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/88) open for other methods.
2. [A073](approaches/A073.md) lets the positive search return an arbitrary alternative W and drops preservation of the two points. The [new article](../paper/oneinput.tex) and [matching PDF](../output/pdf/oneinput.pdf) extend the catalogue to 26. [Proof and publication checks](../reviews/oneinput.md).
3. The lead's next question is whether two inequivalent solutions force a distinguishing H for each Z. In a finite counterexample the Z from A073 and its applications never reach the fixed set. Try replacing several selected arguments inside a representative of a fixed class. Require both outputs to be fixed and prove they differ under β. Merely locating a copy of Z by [universal generation](claims/C006.md) gives neither conclusion. Keep this separate from [changes in classifier data](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/104).

### A074 · Classifier data

The [raw change proof](approaches/A074.md) obstructs the indicated method even if one allows reversals and changes inside closed contexts. Its sequence is chosen after C and before any return maps. The lead will compare the failure of recovery with the failure of reflection under each single proposed equation. [Issue 108](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/108) has a separate owner for delayed preimages and is outside this release. Do not count solutions that require the extra equations.

### A075 and C026 · Equations and histories

13 December 2026 · [Issue 109](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/109) · [Approach](approaches/A075.md) · [Theorem](claims/C026.md) · [Working paper](../output/pdf/equations.pdf) · [Source](../paper/equations.tex)

1. [The single equation test](../formal/FrontierResearch/Equations.lean#L261) now includes arbitrary finite chains. Under finiteness one Z protects every fixed pair against every Z = W. Its contrapositive requires a collapse at each Z, permitting the pair to vary.
2. [The simultaneous test](../formal/FrontierResearch/EquationHistories.lean#L249) uses any array of pairwise disjoint histories. For each such array, seek an assignment constant on each row with values from the fixed set that forces two different fixed classes equal. The pair may depend on the array. A prescribed finite list cannot suffice.
3. The remaining test for the lead is whether a nonfixed history whose terms generate every closed term allows a substitution with this property. Check the exact generation hypothesis first. [C006](claims/C006.md) gives generation for fixed points only. [C008](claims/C008.md) needs an observation varying on fixed inputs. Neither makes arbitrary terms along a history universal. No promotion of the extended fixed points to β is justified.

### A076 · Delayed return through later labels

13 December 2026 · [Issue 108](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/108) · [Results and limits](approaches/A076.md)

Accepting inputs by searching an entire later suffix gives incoming maps to the new data. It does not provide the desired return from those data to the old ones. A mixed input defeats every replacement for the first constructed classifier. A second classifier passes all those mixed tests and fails elsewhere. For [C016](claims/C016.md) at n = 1, the next question is to find a third input depending on the classifier, with a proof valid for any exact kernel, or construct a classifier satisfying both laws. The rule family in this proof must already respect β up to E. Do not use the proposed new inverse to verify that premise.

### A077 · Fixed inputs before the choice of maps

13 December 2026 · [Issue 111](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/111) · [Proof](approaches/A077.md) · [Checks](../reviews/A077.md)

Use the finite inequation theorem of [A075](approaches/A075.md) on every pair of distinct reversal-fixed data. Read different coordinates of the same protected term. Duplicate the first label of each raw pair to obtain inputs fixed by reversal. Every successful image under a map sending two anchors to distinct anchors lies on a proper two-cycle. Distinct indices cannot meet even when the maps and orientations differ. The second list in [A076](approaches/A076.md) succeeds on the entire sequence and still fails elsewhere. The next test for [C016](claims/C016.md) needs to handle inputs without a genuine first label or exclude such a map by another argument.

### A078 · Finite counts from two exact rows

14 December 2026 · [Issue 112](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/112) · [Claim C027](claims/C027.md) · [Checks](../reviews/A078.md)

Independent products in [A010](approaches/A010.md) would give powers of two from a two-class example. The dependent chain gives every positive finite size if Q A fixes precisely A and B while Q B fixes only B. All solutions must be accounted for in both rows. A normal example passes the four table tests and fails the upper bound. Look for such a Q without demanding a constant second row. A two-class example, the second row and the global equations used in the iterate test remain separate obligations.

### A079 · What the reversed singleton would give

14 December 2026 · [Issue 113](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/113) · [Claim C028](claims/C028.md) · [Checks](../reviews/A079.md)

Under the reversed rows, a three-tag collision gives a binary term with a unit on the two fixed letters. A unit at A suffices. For unit B it suffices to bring one value on A,A back to either letter with a closed map fixing both. Try this for one term of our choice. The [four-cycle](approaches/A079.md#a-four-cycle) separately needs exclusion of all closed walks of length four outside the two letters. A finite search cannot give that exclusion. Neither question assumes that the reversed rows exist in pure β.

### A080 · Recognition at a finite stop

14 December 2026 · [Issue 110](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/110) · [Result](approaches/A080.md) · [Review](../reviews/A080.md)

The guard can validate a hit using its own new equation. To obtain the [C016](claims/C016.md) return one must preserve agreement with all other data hits and cover every closed input. The next [separate test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/114) asks whether it suffices to handle slots filled by terms with no abstraction reduct. A verified answer on any finite list alone would leave the issue open.

### A081 · Assigning periodic histories

14 December 2026 · [Issue 115](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/115) · [C029](claims/C029.md) · [Review](../reviews/A081.md)

The delayed proof can use a preimage of its target at the required depth. Periodic targets give enough preimages for every delay. Use a finite prefix and cancel on periodic classes only. This gives a common return time restriction on the new orbits. It does not force a return. The next question is whether some periodic assignment to every disjoint array missing the fixed classes must identify two old fixed classes, with the pair chosen after the array.

### A082 · The limits of a choice of fixed points

14 December 2026 · [Issue 113](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/113) · [Control](approaches/A082.md) · [Checks](../reviews/A082.md)

Both exact rows, binary axes on every element and an extensional operation choosing fixed points with parameters do not by themselves yield either update of C028 in the tested language. The four-element calculation extends to a countable example with nonrepeating orbits. The examples fail the genuine β congruence test of C026. The next question needs information about λ-terms beyond these operations.

### A083 · Testing returns along one sequence

14 December 2026 · [Issue 114](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/114) · [Result](approaches/A083.md) · [Checks](../reviews/A083.md)

Choose the sequence before all classifiers. For each fixed finite list of proposals, unboundedly many joint hits force one proposal to work at every slot. Recover all closed inputs using exactness and the first data equation. There is still no triple with the required unbounded hits. [Issue 116](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/116) tests what a closed map must reveal on repeated raw arguments.

### A084 and C030 · One array for all inequalities

14 December 2026 · [Ordinary proof](approaches/A084.md) · [Theorem](claims/C030.md) · [Paper, §7](../output/pdf/equations.pdf#page=6) · [Lean](../formal/FrontierResearch/TailAssignments.lean#L286) · [Checks](../reviews/C030.md)

At each row test the next inequality and keep every old test valid by storing the earlier equations in pairs. This gives an explicit computable upper bound on how many rows to drop for any given pair. The starts of such an array cannot be computable if F has two periodic classes. A proposed argument using an enumeration of the starts would therefore fail. The missing step is to obtain a positive test from the actual reductions that holds on infinitely many rows and misses some periodic target, assuming finitely many fixed classes above one.

### A085 · The tree of repeated responses

14 December 2026 · [Issue 116](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/116) · [Result](approaches/A085.md) · [Review](../reviews/A085.md)

Use a finite cyclic prescription to test partitions of the tree. For one closed answering map, preservation of the pair equations requires equal parents to have corresponding equal children when siblings are separated. The constructed algorithm on codes permits every partition, so the same closed term cannot match it twice. This leaves a different completion open. [Issue 119](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/119) asks whether both labels of a compatible rule can respect every added input equation.

### A086 · Nested choices on the other rows

14 December 2026 · [#120](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/120) · [C031](claims/C031.md) · [Review](../reviews/A086.md)

Assuming the reversed rows, failure of any count forces a third parameter outside the two letters. Test the [local version](approaches/A086.md#where-a-failed-test-occurs) next. When two selector calls are nested, a change in the right parameter must sometimes yield a third value. Try to choose a join avoiding such changes at every stop. A claim about fresh tags alone needs a proof covering arbitrary reducts of the parameters.

### A087 · Comparing one label under two equations

14 December 2026 · [#119](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/119) · [A087](approaches/A087.md) · [Review](../reviews/A087.md)

The two lists of A076 fail even when the two input equations are used separately. The [next test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/121) asks for one exact classifier whose label range meets the two congruence classes at every input. Success would leave simultaneous realization by closed terms open.

### A088 · One equation on the late inputs

14 December 2026 · [#121](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/121) · [Statement](approaches/A088.md) · [Checks](../reviews/A088.md)

One additional equation can impose prescribed identifications on all acceptable labels in the specified tests. It can also act on the inputs when no answer is possible. To rule out answers everywhere, try to force reflection of the raw relation at a single index, between a chosen datum and its reversal. [The proposed obstruction](../notes/scalar-return.md#9-remaining-question) needs an argument beyond exactness in β.

### A089 · Reading a free argument

14 December 2026 · [#123](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/123) · [C032](claims/C032.md) · [Paper](../output/pdf/composition.pdf) · [Independent checks](../reviews/A089.md)

[The finite reduction](approaches/A089.md) compares two substitutions into the same path, keeping the replacements at surviving recursive calls identical. It classifies fixed functions of λh x.F(h(R x)) relative to F. Next test whether two different F-fixed classes allow a closed map from these functions into F-fixed points that distinguishes two members of a closed family. Agreement on every closed argument alone does not give the open reduction.

### A090 and A091 · Eventual entry and asymmetry

14 December 2026 · [#122](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/122) · [#125](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/125) · [Checks](../reviews/A090.md)

[Repeated application](approaches/A090.md) gives the required count if one exact classifier admits reversal and entry for every zero. [The simultaneous test](approaches/A091.md) shows that the first hit at one selected zero has consequences for all indices. The linked classifier of A071 passes all the individual asymmetry tests while missing every outside input forever. Test the stronger inequalities between opposite words under the same hypotheses. Keep [#124](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/124) on possible maps between label ranges separate.

### A092 · Comparing two actions after the same number of steps

14 December 2026 · [#126](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/126) · [Proof](approaches/A092.md) · [Checks](../reviews/A092.md)

The further test in [#122, §2](../notes/feedback-return.md#2-a-uniform-cutoff-for-symmetry) can exclude a map passing all individual asymmetry tests. Given a first-label map, one protected mixed input whose first image is fixed already prevents the selected zero from entering. Next look for a reversal which passes all comparisons by opposite maps from some common depth, and check for a permanent miss on a different input.

### A093 · Prescribed inputs and labels

14 December 2026 · [#124](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/124#issuecomment-7687969992) · [Result](approaches/A093.md) · [Checks](../reviews/A093.md)

After [the one-label counterexample](../notes/label-fibers.md#6-a-single-classifier-with-two-different-pairs-of-maps), require the right answers at both symmetric data and the specified sequence Z(dᵢ) from one pair with joint answers everywhere. A choice of different input slots for each label is insufficient. Keep the separate [opposite-action comparison](approaches/A092.md) conditional on its own hypotheses. [#127](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/127) first tests the two specified symmetric data for the same classifier.

### A094 · Arbitrary uses of one equation

14 December 2026 · [#128](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/128) · [Proof](approaches/A094.md) · [Checks](../reviews/A094.md)

One chosen X protects the same pair after any later depth in each separate test. Adding two equations at once fails even for the projection and raw swap. For [#122](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/122), fix a protected Z and consider all K that attain both symmetric values. Any reversal with entry at X must produce a cycle outside the set of K Z. The whole orbit from X must also avoid every orbit from K Z. Can one H meet this condition as Z varies? Keep individual and joint extensions separate.

### A095 · Selected returns

14 December 2026 · [#127](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/127) · [Result](approaches/A095.md) · [Checks](../reviews/A095.md)

[A098](approaches/A098.md) excludes separation of A,B in the two-block attempt below. Full return requires all blocks in this family. Check a common rule for answers at convertible inputs against [the two valid but incompatible choices](../notes/anchor-rows.md#forcing-a-merger-with-two-valid-choices). To use size induction, keep the same reduct of the printed inputs. Extending it by confluence loses the size bound. Keep the [entry question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/122) separate.

[The parameter test](approaches/A095.md#which-expressions-could-vary) rules out varying one anchor while keeping the other fixed in the stated grammar. Even a varying tag has only five values at the preserved anchor. Any further attempt with that test must allow more general dependence on both inputs and still justify the equation at **every** closed parameter. If both directions vary, [one map separates all their values](approaches/A095.md#one-map-separates-all-attainable-values). Test whether even one variation can reach an image of a guarded input under a map attaining both anchors.

### A096 · One label and mixed inputs

14 December 2026 · [#129](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/129) · [Result](approaches/A096.md) · [Review](../reviews/A096.md)

Separate finding the reverse label on genuine inputs from returning a genuine pair on every closed input. The latter range condition is essential. For the original two laws also keep the first reader. In the no-partner case test whether a row or column choice is nonconstant on the labels and differs from each of the two orientations of the diagonal as a function. [A096](approaches/A096.md#what-one-more-search-can-add) counts the resulting cycles if those tests pass. The existence of a correction for any exact classifier stays open. On the [full grid](approaches/A096.md#counting-the-entire-square-of-labels-and-partners) distinguish the two symmetries on independent inputs from a symmetry only on the diagonal. The three formulas classify these cycles, without settling which symmetries can occur in λβ.

### A097 · Repeated correction

14 December 2026 · [#131](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/131) · [Result](approaches/A097.md) · [Review](../reviews/A097.md)

Combine two independent copies of any calculation and test which inputs still matter. If neither of the two idempotent operations adds an essential input, the explicit partner formula works. Under the stronger assumption of no partner, [the signed count](../notes/arity.md#5-from-identities-to-actual-cycles) uses k sources chosen after a cutoff for that k. To get infinitely many cycles from one finite set of sources would require a further argument. Neither claim rules out a finite number of fixed classes.

### A098 · The priority obstruction

14 December 2026 · [#130](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/130#issuecomment-7690378921) · [Result](approaches/A098.md) · [Checks](../reviews/A098.md)

Stop searching priority orders for A095. Its additional feedback rule forces the wrong diagonal identifications. Outside this list, test whether a single closed operation on the data can exclude extra responses for two distinct targets. For the original slots and the exposed pairs keep the operations on their own data. A function on one representation need not transfer to the other.

### A099 · Simultaneous equations

14 December 2026 · [#132](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/132) · [Proof](approaches/A099.md) · [Checks](../reviews/A099.md)

Use the two oriented reader links to test any prescribed datum. Assemble fixed-point tests with the two old tags. With at least one selected solution, feedback excludes every extraneous solution at every positive period. If two distinct selected data survive, the [two-target obstruction](approaches/A099.md#why-the-target-has-to-be-fixed) prevents one selector for arbitrary bare targets. The [two chains](approaches/A099.md#strict-chains-from-two-selected-data) cannot arise by A103.

### A100 · Common solutions and diagonal identifications

14 December 2026 · [#134](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/134) · [Proof](approaches/A100.md) · [Checks](../reviews/A100.md)

For finite solution sets, combine any finite list of parameter changes into one selector with separate inputs. Apply the β-range theorem to each change, keeping the others neutral. Use stream projections to test the resulting infinite square of raw identifications. A103 excludes the two-solution premise, so the [diagonal test](approaches/A100.md#a-common-starting-expression-for-the-diagonal) needs another family.

### A101 · One context and two local inputs

14 December 2026 · [#133](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/133#issuecomment-7691407321) · [#135](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/135) · [Proof](approaches/A101.md) · [Checks](../reviews/A101.md)

One directed change on data can realize a whole path under the return laws. Testing all tables certified on raw pairs remains insufficient. Use the local test at Ω to split the candidate, then use a fixed point to combine a mixed input with the second fixation. A second check lifts common success on every pair of zeros to every closed pair. A083 gives one cutoff for all programs in the example. The lead retains the question of covering pairs everywhere with finitely many successful codes at one pair.

### A103 · Three feedback calls

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Result](approaches/A103.md) · [Checks](../reviews/A103.md)

Use both reader tags on each slot. Two nested insertions force a swap on the targets and exclude a diagonal. Feedback on a square contradicts this. Test the [restricted search](../notes/restricted-feedback.md#5-consequences-and-the-reduced-search) where the only eligible call is reversal. The unrestricted construction cannot keep two different selected data.

### A104 and A105 · Two simultaneous equations

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [One link](approaches/A104.md) · [General construction](approaches/A105.md) · [Checks](../reviews/A105.md)

Use a single repeated transposition to separate the anchors, then an enumerable block and the identity lift to realize arbitrary common counts. A merger preserving answers fails in general by C008, and a uniform selector fails even at two singleton rows. To look for a single operator, test first-component feedback with few selector values at the accepted label. Distinguish ordinary selector values from the canonical solutions of C022.

### A106 · Depth of finite observations

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Result](approaches/A106.md) · [Checks](../reviews/A106.md)

Double the number of rounds per iteration at a C012 collision and transfer the estimate to the second deep image. Test whether a collision can force one bound for every observation. Parallel times agree asymptotically at periodic points. Differences hidden under inactive heads still require another argument.

### A107 · A fastest fixed class

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Result](approaches/A107.md) · [Review](../reviews/A107.md)

Use complete developments to compare the times on four fillings of a context. A repeated probe value matches every other solution up to additive overhead. Any proposed exhaustive pair must contain a fastest point. Can one of the two fall arbitrarily far behind the other? The two-counter test shows why the ratio estimate alone would not answer this.

### A108 · Two closed probes

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7695598789) · [Result](approaches/A108.md) · [Review](../reviews/A108.md)

Use cancellation and inert substitution to replace the open law in C022 by two independent periodicity tests. Check the strictness of the closed tests and exclude whole productive components. The next issue is whether a feedback equation can eliminate all missed components while retaining two accepted points.

### A109 · One array across operators

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7696730047) · [Result](approaches/A109.md) · [Review](../reviews/A109.md)

Store a history at each operator, search for any request with preimages at all depths and use a failed depth for the converse. Check finite proof support, variable phases, oracle searches and the exact role of recognizing the two alternatives. Can distinct fixed classes force a return on every array with the syntax cutoffs?

### A110 · Finite lists of templates

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7697020359) · [Result](approaches/A110.md) · [Review](../reviews/A110.md)

Choose a fresh rigid head for an arbitrary finite list, project reductions of the specialized guesses and keep an unlisted second anchor. Check the one-step rule and the computability of the sublist it requires. Can one recognize the complementary cases under symmetric proofs?

### A111 · Prescribing meetings

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7697542977) · [Result](approaches/A111.md) · [Review](../reviews/A111.md)

Use finite approximations with one current term per component. Test early mergers with incompatible assignments and change to a supplied periodic realization on detecting a cycle. Check exact phases and partial procedures for producing fixed terms. Can a uniform family of such procedures meet every complete orbit?

### A112 · Computing an infinite list of answers

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7697830527) · [Result](approaches/A112.md) · [Review](../reviews/A112.md)

Require paired links on two copies of every slot. Allow one action on each infinite c.e. set and prevent a return to the opposite slot using an acyclic graph between groups. Compare a bound on degree with a bound on induced matchings. Can an infinite fixed set of a single operator have no computable transversal?

### A113 · Extending a periodic match

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7697742767) · [Result](approaches/A113.md) · [Review](../reviews/A113.md)

Alternate source and target names, preserving relative times through later identifications. Test mixed orientations by commanding a missed point, and test the need for surjectivity in the direct limit by diagonalizing against the time returned. Which periodic actions have any representative given by a closed combinator?

### A114 · One computable injection for each count

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7697963896) · [Result](approaches/A114.md) · [Review](../reviews/A114.md)

Allow program columns of declared modulus, collapsing exactly the gcd-one directed cycles. Simulate a growing weighted graph with minimum height zero on free components. Check later changes of period, late fixed colors and what survives a projection. Which unions of components containing both anchors admit closed representatives?

### A115 · Realizing actions on components

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7698114086) · [Result](approaches/A115.md) · [Review](../reviews/A115.md)

Add unary and binary calls to the literal list and descend on common reducts. Test retractions by finite selection at a binary operation with readable solution cycles. Transfer to the two-slot range and test entry at arbitrary times, including zeros. Can an extension have no fixed point on the components it leaves outside?

### A116 · Preserving fixed classes and amplifying proper periods

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7698212133) · [Result](approaches/A116.md) · [Review](../reviews/A116.md)

Make a single block of periodic inputs whose first component stays fixed. Put a marker on one phase of a stream and test every comparison of cells by following successive tails. Can a proper cycle survive over a fixed projection if the exceptional set is reduced?

### A117 · Choosing one of two answers

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7698212133) · [Result](approaches/A117.md) · [Review](../reviews/A117.md)

Protect two slots at the least vertex, then realize the same two answers per parameter by simultaneous equations and a prefix operation on names. Compare the selector costs with a joint family from a hypothetical finite example. Does the version with one closed default admit a single closed realization?

### A118 · Finite return tests and a varying parameter

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7699918092) · [Result](approaches/A118.md) · [Review](../reviews/A118.md)

Force the map to answer its own probes, stabilize finite comparisons, and test which agreements suffice for recovery of one closed operator. Transfer the open diagrams and the identity argument to a sequence with partial computable witnesses. Can all finite tests pass without a retraction?

### A119 · The last block in a symmetric proof

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7700362646) · [Result](approaches/A119.md) · [Review](../reviews/A119.md)

Compare ordinary paths after erasing rigid terminal blocks. Transport dates both to the terminal application and to its head variable. Does every infinite case admit a finite certificate of exclusion?

### A121 · Prescribing answers on a copy

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7701869195) · [Result](approaches/A121.md) · [Review](../reviews/A121.md)

Make one reader per program that fixes all slots. Impose an arbitrary table before the self-tests and avoid each ordinary program on a final segment of rows. Would ordinary values at every ground input force a single closed representative?

### A122 · Settled ordinary answers

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7702537421) · [Result](approaches/A122.md) · [Review](../reviews/A122.md)

Interpolate the limit itself, recover two operations on two copies, and compare a common bound on answers with an unbounded allowance using least input codes. Can one force the common bound on a successful run?

### A123 · Finite payloads at a zero

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7702409259) · [Result](approaches/A123.md) · [Review](../reviews/A123.md)

Finish the two normal generator blocks in waves, then follow zero marks and count the payloads. Test normal raw values, a least-code reader and the image with a visible projection. Can the unbounded end of a link make equation (4) possible?

### A125 · One depth for changes above a fixed tree

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7703247042) · [Result](approaches/A125.md) · [Review](../reviews/A125.md)

Compare the visible heads of both axes, vary a parameter through a second-deep tree and replay the same queries for two compatible inputs. Can the lower approximations on Ω attain the entire fixed tree at finite depth?

### A126 · First uses of a recursive input

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7703951404) · [Result](approaches/A126.md) · [Review](../reviews/A126.md)

Vary a single address before its first use. Test whether both open equations alone force the lower bound. Follow a required recursive name through a common reduct, including possible displacements inside a nested bracket. Can the head steps themselves be counted?

### A128 · A quadratic lower bound on demanded arguments

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7704544783) · [Result](approaches/A128.md) · [Review](../reviews/A128.md)

Swap two unused tags and project the corresponding head prefixes to a common reduct. Sum dates at the same observable positions. Can the earlier spines be forced with the terminal parameter still free?

### A130 · Forced arguments with the terminal variable free

14 December 2026 · [#138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7705465458) · [Result](approaches/A130.md) · [Review](../reviews/A130.md)

Delay internal redexes even for divergent payloads. Compare the cost of reaching the target components with the dates that survive. Cut at the first terminal call. Can a whole call be required as often as the open triple?

## 14 December 2026 · Complete calls and hidden arguments

[A131](approaches/A131.md) extends the bound to four components and allows descent into an argument behind a permanently stuck function. With finite fixed count, a high use forces solvability and hence a uniform Berarducci tree bound in the unsolvable case. Test whether the argument can be followed through repeated consumption and return, including a head with no stable application.

## 14 December 2026 · Arguments that are consumed and returned

[A132](approaches/A132.md) separates fixed points by the rightmost leaf for a fresh-variable test. Two hidden readers must split a minimum common size exactly, and finite coverage already forces a persistence property at one anchor. Test how much of that property is compatible with the exact kernel and the two distinct anchors.

## 14 December 2026 · Additional links to one anchor

[A134](approaches/A134.md) realizes the A132 persistence conclusion with an exact kernel and two distinct anchors. Indirect calculation of one slot gives infinitely many extra fixed classes. Can an assignment allowing indirect calculations in both slots still support descent and reach every extra class? Test the ordinary interpolation obstruction independently of this list.

### 14 December 2026 · Bounding agreement on an entire copy

[A135](approaches/A135.md) uses the earliest β-name of each input to protect a row of guesses. A positive certificate flips the predicted bit. The resulting settled runs retain all A118 tests but have only finitely many agreements per program on a fixed copy, starting from any settled run. For existence, can the witnesses to finite coverage be selected to give a uniform finite bound at infinitely many of the A083 zeros? See [the implication still needed](../notes/interpolation-kernel.md#7-the-unresolved-implication).

### 14 December 2026 · Independent changes after reduction

[A137](approaches/A137.md) extends the collision test to arbitrary doubly deep points, and uses the actual syntax of finite interpolants. [One open representative](../notes/finite-sections.md#6-one-open-term-before-choosing-the-observer) at X works for every varying observer. Which constraints on these representatives follow from requiring one map to fix the whole range? Check compatibility with the open return equations and the failure of raw choice at just two data.

### 14 December 2026 · Equations at a free fixed point

[A140](approaches/A140.md) gives one closed family for varying operators. Two tests on the auxiliary image suffice for a global return, and at each missed anchor two tests already exclude evaluation. Direct transport of these probes through slots fails. Can a closed encoding inside the original range force a closed tag from evaluation at a missed anchor without requiring an observable decoder? Check both the arbitrary operator case and the original A118 [recovery criterion](../notes/finite-interpolation.md#1-result).

### 14 December 2026 · A prediction at moving slots

[A141](approaches/A141.md) needs a single correct prediction infinitely often on a schedule meeting the range tests on universal slots. Can a choice of finite interpolants force infinitely many agreements with a fixed finite list? In parallel, test [the slot structure theorem](../notes/evaluation-in-slots.md#3-what-one-slot-input-forces) on a collision of two fixed point choices for an unrestricted operator. Check for binder dependencies before removing a slot layer.

### 14 December 2026 · Slot prefixes and erasing a parameter

[A142](approaches/A142.md) reduces full slot transfer under a collision to one free-variable erasure test. Investigate the cofinal nesting forced around every occurrence that cannot be erased. To address identical erasures on all slots, vary the retraction action in the [moving prediction test](../notes/evaluation-in-slots.md#1-a-sufficient-test-for-one-ordinary-operator). Does a single retraction force infinitely many actions already on slots?

### 14 December 2026 · Varying returns

[A145](approaches/A145.md) reduces a nontrivial feedback cycle to variation in a closed family of returns. Test [the two equations](../notes/slot-returns.md#6-next-question) for a single edge and compare with arbitrary congruence proofs. Separately, can the selector method give a restriction on the fixed classes of an arbitrary closed operator without assuming a return?

### 14 December 2026 · Reverse equations

[A147](approaches/A147.md) excludes reverse chains after two steps under a return, data units and quietness at the last slot. Before using this for an obstruction, test whether printing links justified by reverse proofs can enforce uniform strictness with no return. Can the same method preserve exactly two exceptional solutions while excluding all others?

### 14 December 2026 · Guarded equations

[A149](approaches/A149.md) supplies exact classifiers with unique guarded solutions. The first unguarded coordinate can preserve arbitrary counts. Try varying it with a guarded parameter, requiring a second solution only at the distinguished value and congruence to the canonical solution everywhere else.

### 14 December 2026 · Route A

[A151](approaches/A151.md) gives a binary generator under a finite-state separation hypothesis. The universal zero pair refutes that general hypothesis, including after a common observation. The whole-redex version handles this test case. One nonidentity operator defeats the entire binary family on every pair of exits, even allowing any prescribed enumerable menu with finitely many open bases per operator, arbitrary closed substitutions in them and arbitrary surrounding expressions reducing to their hole. The operator depends on the menu and has infinitely many further fixed points. The same answer lies in a closed injection of all β-classes into the fixed set, on which any classification by integers computable on the promise of fixedness must be constant. A proof using actual finite exhaustion must use more than coverage of these programs.
