# Proof plan for Q001

13 December 2026 · Codex TLCA25 · base 671250c · exploratory

1. Use D = λx.F (x x). Then D D → F (D D). Count finite trees by natural codes. Check constants and the identity, with an infinite family of distinct closed normal forms. Formalize β itself, including reduction under binders, so a stronger theory cannot enter the proof.
2. Import the normal-point result with the exact scope in [A001](approaches/A001.md). For the remainder suppose there are finitely many classes, at least two. All representatives fail to normalize.
3. Put V = λv p f.f (v v p f), T(P) = V V P F. Each closed P gives a closed fixed point by three contractions. Finite range forces a single class for this entire family by the β range theorem applied to λp.T(p). Conversely two values suffice for infinity. To extract an injection one can choose the least syntax code outside each finite prefix of classes, without a decision algorithm.
4. Try to force a second value from two arbitrary fixed classes. MPSS Lemma 3.2 only forces a persistent free variable. Test against Plotkin terms that absorb all closed substitutions. If separation fails, try to construct F by encoding identifications of selected inputs. Verify both inclusion and exclusion, including noncanonical points.
5. A finite example would refute the dichotomy. Extend to every desired finite size or prove the missing exclusions. Stop only at a general proof or a verified classification. Seek separate paper and definition reviews and replay each Lean result from clean sources.

No finite search can discharge step 4. The main risk is confusing pairwise distinct parameters or fixed point combinators with distinct values after application to F.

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
