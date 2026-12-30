# R2 | S26-2040 | Outside solutions for the two final operators

**Verdict for C0.** No outside witness in three targeted attempts. Bounded hunt **UNKNOWN**. Separately, the ordinary argument below gives the following conditional answer for **every** closed u,z, including terms with no finite distinguishing observation. Write ≃ for pure β.

    Q u z ≃ z   iff   (u ≃ A and z ≃ A) or z ≃ Y.                     (1)

The conditions are the stated controller deliveries on the literal inputs and the list behaviour checked below. Lean verifies the implication from the explicit abstract hypotheses, not the installation. S(Q Y) has one class even in case of merger. S(Q A) has two classes if A ≄ Y, one otherwise. No conclusion on separation or Q001. The constructor was read statically. I found no discrepancy, did not run it or expand install(), and do not claim a machine proof of its self-reconstruction.

## Blind hunt and bounds

Only the supplied extract and pinned public records informed the first assessment in blind.md. Each schematic test below used both u=A and u=Y. The bounds are on candidate forms, not on all terms of a size. All displayed reductions are finite with fresh binders. No changes inside Q, q, K, P or either installed list.

**How a candidate reaches the final equation.** For a closed unary program X define

    c = Yfix (λd.q u (X d)),    z = X c.

These are finite closed terms. Then c ≃ q u z. Whenever F_c(X c) ≃ X c, the actual Q u z reduces to F_(q u z)(z) ≃ F_c(z) ≃ z. If X works at every closed key, we can tie it at u=Y first. The proof of (1) forces c ≃ K, z ≃ Y there, hence X K ≃ Y. Tying the same program at u=A also forces c ≃ K, hence the answer is again Y. This last step rules out even a distinct A answer for a uniform selector. No assumption of a unique solution to the tying equation.

1. **Moving state, e=1,2.** Use L(t)=λw.t, S(t)=λk.k t, D'=λm x.m x (L(x σ (x π x))), C=D' σ D'. Four head contractions give L(D' σ (D' π D')), and four inside give L(C). Put R=λs v.F_c(s s (S(L^e(v I)))), X_e c=R R (S(C)), abstracting c around this expression. Two supplies and S(C) I → I C → C give F_c(R R (S(L^e(C)))). Reducing C inside the old operand of F_c(X_e c) by e emissions gives the same term. Thus closure and actual fixedness hold. The comparison with Y above defeats separation on the stated premises.
2. **Alternative diagonal, m=2,3.** D_m=λx₁…xₘ.F_c(x₁ … xₘ x₁), X_m c the left application of m+1 copies of D_m. Abstract c. The m head supplies give precisely F_c(X_m c). This verifies closed fixed points even for the three-binder spelling. Both tied values again equal Y under (1).
3. **Terminal shape.** Use a self-application (λs.W_c(s s))(λs.W_c(s s)) as X c and tie as above. With W_c(t) equal to Ω c V(c,t) or Ω c V(c,t) P I, the unfolded left side has 2 or 4 operands after Ω. The required right side has 3. No common reduct is possible since every reduct of Ω is literally Ω. With W_c(t)=Ω c V(c,t) t, a join forces z ≃ P by projection of the last operand. This is only a necessary condition, not a certificate for that variant. All three are closed. No outside solution can result. In particular changing a recursive half in a way that also changes the terminal does not preserve the required equation automatically.

No random search, normal-form filter, η, observational quotient or bound on divergence. Stop after these three tests because the same universal obstruction handles all closed inputs. No earlier attempt at this specific final-operator tie was used. I did not retry the stopped price or retained-key estimates.

## Controls and what changed

For the **modified weighted list only**, hidden-state.md §§2–5 gives X_e as above fixed for each c with distinct positive speeds at that same c under its delivery and price premises. Take e=n+1. Tying transfers this separation to every final u in that modification. Indeed z_i ≃ z_j implies c_i ≃ q u z_i ≃ q u z_j ≃ c_j, hence X_i c_i ≃ X_j c_i. Same-key separation gives i=j. This proves infinitude of the modified final fixed sets, beyond infinitude of raw rows, with no injectivity of q or cross-key separation assumption. Finite syntax gives the countable upper bound. The ordered-history control has the same transfer if its stronger premises hold. Neither price premise is in the supplied test.

C022's Canonical.collapse supplies a closed C whose entire fixed-point-combinator family agrees but which has infinitely many other classes. Its fixedness, separation and exclusion clauses were read back. Here the coverage argument begins with arbitrary closed z and a finite β join. It never requires z to be a fixed point combinator applied to Q u. The retained-key estimate concerns costs on a particular path and is not used for coverage.

## Challenge to universal coverage

**Off K.** Let c ≄ K and x ≃ F_c(x) be closed. Church-Rosser gives finite forward reductions to an identical endpoint, with single contractions encoded as parallel rounds. The proof uses the actual syntax of c,x,F_c(x). No quotation of a live argument is required. The exact record occurs at finite index i. In the supplied seek, the assigned index is strictly increasing from a first value ≥0, so at most i advances from the empty word suffice. Zero-length arms still require literal endpoints. The p≤8 condition changes only the lower bound on i. Neither p>8 nor an expensive diverging x is excluded. No bounded meet of c and K can succeed.

For that approved record put v=F_c^(i+1)(x), l=[c,v], r=[c,b(c)]. At level i after i front expansions along the incoming token, use the back on List(l) and the front on List(r). With A_i(w,t)=f₀ f₀ g₀ t_i (a w) t, G_i=g₀ f₀ g₀ t_i, J_i(w)=A_i(w,G_i), both reach A_i(l,J_(i+1)(r) G_i) in the same context by the two deliveries. Thus v ≃ x ≃ F_c(v) ≃ F_c(b(c)) ≃ b(c). This uses congruence with the same P. No cancellation of the list and no presupposed equality of the two answers. A missing literal proof or a wrong rebuilt field would invalidate this step.

**Literal tester converse, including unfinished lists.** Let T(d)=λh.h d₁ … d₆. Call a closed payload good if it is β-equal to I or to T(d) with some designated pair β-equal. Under the key controllers all closed outputs are good. To challenge a false positive, suppose L₀(T(d)) ≃ L₀(I). In a common reduct open the outer binder at fresh a. The first side still has its original a T(d') with d_j →* d'_j. On the second side every a applied to a closed payload has a good payload, including underneath an unsupplied template. Here is the local invariant needed for those statements.

* Treat a w as one wrapper, reducing w internally. The only a occurrences initially are these protected heads, with no free a in payloads. Keep the exterior labels F,G,N,Yw,Tail for the two templates, indices, wrappers and tails. F takes F,G,N,Yw,Tail and G takes F,G,N, both returning Tail. Include Tail Tail : Tail with disjoint linear names. A fully supplied tail cannot expose a λ at its root by these rules. An exterior redex is therefore a template supply, including a partial one, or internal work. No step supplies a or peels off its first argument.
* The wrapper and tail parameters occur once each. F,G,N arguments have no free linear name, since only templates or their parameters supply F,G and index expressions supply N. Partial supplies cannot yield F or G. Substitution thus preserves exactly one old wrapper, even when reducing under binders. Its closed payload only reduces internally.
* On the I side require every pending index to become β-equal to some t_j under every filling of its pending index variables by closed terms β-equal to indices. Require every wrapper payload to become good under these fillings. These properties hold initially by S(t_j) ≃ t_(j+1), the key deliveries and congruence. An index supply composes fillings. Other template supplies copy only wrappers satisfying the same assertion or transport a linear wrapper unchanged. Internal reductions preserve the assertions by substitution and β-transitivity. In particular any closed payload is already good by filling pending indices with t₀. This weaker invariant needs no free path or synchronized address on the two sides.

The old six-tuple cannot be I by the head spine under λ. Comparing two such tuples projects six β equalities by confluence. Thus d has a matching pair. Conversely a matching pair can be replaced by identical closed common reducts in the tuple. The key enumeration prints that literal tuple against I, so the two-expansion calculation gives equality with K. This proves the specialized tester law given its key deliveries. An arbitrary archived classifier law alone would not justify switching to this L₀.

**Final step.** Unfold q once. At c=q u z the tester law says c ≃ K exactly when (u ≃ A and z ≃ A), z ≃ Y, or z ≃ b(c). The first clause uses projection of [u,z] against [A,A]. If Q u z ≃ z and c ≄ K, off-key coverage gives the third clause, a contradiction. Now c ≃ K and the third clause implies z ≃ b(K)=Y. Conversely either listed case gives c ≃ K. Both A and Y are fixed at K by B₀ B₀ → (B₀ M B₀ D I) P →* F_K(P) with the old and terminal P separate, and by unfolding R_K R_K. This proves (1). Even an extra raw K solution outside {A,Y} would fail the tester at K. Equality with its original K field would force the same key by projecting through Ω.

## Scope of replay

The supplied source was inspected as text, including keydefs, pack, strip, plain, meet, path, seek, quote, fill, protect, decoder and send. The nine binders at the controller hole comprise four two-binder boxes and j. The front additionally crosses y,z, giving indices 11 and 9. The old hole in the decoder becomes s s, distinct from the final operand. The finite meet explores either side one round at a time and the side flag selects the iterate versus the default. These checks support the correspondence. They do not execute the object-language controller or formally certify all its outputs. The ordinary list arguments use the stated deliveries at each finite index. The extract contained no private author coverage proof. I challenged the public heights §§2–4 and retained-key coverage steps against this exact syntax. After blind.md I compared TLCA 25 · S26 R3 · Audit the tester and exhaustive count. The extra point here is the good-payload invariant for the literal tester and the transfer of same-key speeds to final solutions.

**First open implication.** For unconditional use of this audit, justify the literal deliveries at all indices against the installed syntax, in particular that the field checked by path is exactly F_c(x). Given those premises the remaining implication for two distinct classes is A ≄ Y. The padded minimum bound through eight left rounds does not settle it. Next targeted test for C0 is a structural readback of fill/protect on the open old hole, comparing decoder and field against the installed half and field for arbitrary closed c,x. If already certified, focus on separation at p≥9. No new implementation started.

## Evidence and handoff

Pinned commit 779e9762f19ac47d5ebc4315a6453ad8c396325a, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. HEAD and origin/main matched. Formal status clean. Python 3.12.5, pinned Lean v4.33.1. Input SHA-256 5bab2f71d6094904e03e88f90afc905dd554d1167532b0bb79676d4fa4ddb31f. Embedded constructor SHA-256 8f1d6517393e3dcae43881da5cd5f6b967a760493ebcbcd185c6b0d9839711f6 including final newline. Parent digest a81cf79b7abae3bb9042e3ff1f95cc3b8f2c5f15816866d90a30d67a2c1362fe supplied by C0, not independently read.

From the project root, replay with the authorized helper.

    D=swarm/R2
    export TMPDIR="$D"
    git rev-parse HEAD origin/main HEAD:formal
    git status --porcelain -- formal
    shasum -a 256 "$D/input.md"
    sed -n '/^```python$/,/^```$/p' "$D/input.md" | sed '1d;$d' | shasum -a 256
    python3.12 "$D/../lean-slot.py" < "$D/private-test.lean"
    shasum -a 256 "$D/"{checkpoint.md,blind.md,private-test.lean,lean.log}

The helper runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/. First elaboration failed on overloaded • notation. Replacing it by ·ₗ passed with exit 0. No proof placeholders. FrontierResearch.R2.tie and tied use pointFixed. R2.transfer assumes run, choose and same-key separation, with axioms propext, Quot.sound. R2.cover assumes run, off, test, y, fa, fy exactly as in the file, with propext, Classical.choice, Quot.sound. Canonical.collapse has those same three axioms. No repository checks or builds run. These are private scratch results only.

    checkpoint.md     44b49da3f68323e1f909afe465eb345319afd40230c4e39bbfe9ef232705e2d0
    blind.md          4c577d49bb05ff6915116a0a674a0eeb98b107262d6ecb25c308329d79138716
    private-test.lean 7a5e21a82b2e89579d2d8b4dbf0581467f5c34356559780e1e8f62de9c9a9e31
    lean.log          6ce9081e91a465203c97ad5053045541aef6ddef8ad9eea11b502f16528a06f0

All R2 paths released to C0. Nothing retained. No repository, branch, issue, publication or other external writes. No change to .exploration-mode.
