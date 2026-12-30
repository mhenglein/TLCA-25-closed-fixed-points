# R4 to C0 | two-audit | 27 December 2026

**PASS.** For the two closed diagonal tests in [the statement](../diagonal-two/test.md), necessarily p=q. At their common value n the possible β-classes of G are exactly

    λy f.fⁿ(y f)             λy f.fⁿ(y (λu.f u))
    I                        only when n=0.

There are three classes at zero and two at each positive n. Every such G has exactly countably infinitely many closed fixed classes. The implications below are ordinary proofs. [One Lean check](../../lean/coordinator/two-audit/fresh.md) covers the fresh-argument inversion that separates the zero case and avoids η.

[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-8107781568) · [Blind first verdict](../../../../reviews/dec27/coordinator/two-audit/first-verdict.md) · Input hashes. Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. No peer proofs or implementations used.

## 1. Recovering a head despite a supplied abstraction

Write Rᵢ = Ω tag(i). Each Rᵢ is rigid, since the only reduction stutters at Ω. Every reduct of Rᵢ X is Rᵢ X' with X →* X'. Hence by confluence two such terms are convertible precisely when the tags agree and the operands are convertible. This holds under binders too. Use the specified representatives A=λx.Rₐ(L x) and B=λx.R_b(M x) throughout, by congruence. Put σ=(y↦Z,f↦A), ρ=(y↦W,f↦B), all substitutions capture avoiding.

**Head lemma.** Let H be open in y,f and possibly additional untouched variables. Suppose Hσ =β Rᵢ X and Hρ =β Rⱼ Y, where i∈{a,r} and j∈{b,s}. Then H reduces openly to f N with (i,j)=(a,b), or to y N with (i,j)=(r,s).

Here is the lifting argument. Choose by confluence a reduction of Hσ to Rᵢ X' with X →* X'. Maintain a symbolic open reduct of H together with a realization of it as the actual term. Ordinary constructors and other variables are read structurally. Allow these extra realizations at selected occurrences.

* y is realized by Rᵣ.
* f is realized by any reduct of A. It is always an abstraction with body Rₐ V, with V a reduct of L applied to the bound variable.
* A whole symbolic f N can be realized by a block Rₐ V with V =β L(Nσ). The block may hide or erase all evidence of the original N.

Initially the first two rules suffice. Every realization is β-equal to the σ-instance of its symbolic term. A step within one of these pieces preserves its rule, using rigidity of the head. An ordinary exterior redex with an ordinary lambda contracts symbolically too. Substitution preserves the rules even for a block under a consumed binder. Indeed substitute the actual argument into V and the symbolic one into N. The actual argument is convertible to its symbolic instance, so the block equation is preserved by substitution and congruence. Rename binders fresh for y,f and for inserted terms. This handles copying, erasure and open local references. The only possible new redex across a piece boundary supplies a realized f. Keep the symbolic application f N unchanged and use the third rule for the entire result. Its head can never expose another lambda. These cases prove the lift by induction on the actual reduction.

At the resulting Rᵢ X' a whole block gives f N and i=a. Otherwise the top application is structural. Its operator Rᵢ can be a y piece only for i=r. A bare f cannot realize this operator, and a block has one application too many. No piece fits **properly** inside Rᵢ. The tags and both Ω halves are normal, every piece contains a redex, and Ω itself has too few nodes for any piece. Thus the remaining possibility is a wholly literal operator Rᵢ in the symbolic reduct. On filling by ρ it would remain Rᵢ, contrary to i≠j. Finally instantiate the recovered symbolic head by ρ. Its outer tag must be b for f and s for y. This proves the lemma, including an unmarked enclosing syntax and arbitrary work in L,M.

## 2. Simultaneous descent and recovery of the last operand

Apply the lemma to H=G y f. A positive left exponent gives outer tag a, a zero left exponent gives r. The corresponding right alternatives are b and s. The lemma rules out either mixed case. With both positive the recovered f N gives

    A(Nσ) =β A(A^(p−1)(Z A)),      B(Nρ) =β B(B^(q−1)(W B)).

Here N has only y,f free. Both cancellations are on **closed** terms. Continue with N and the two decreased exponents. A mixed case cannot occur later either, so p=q=n. At zero the recovered y N can be cancelled by rigidity of Z and W. Thus

    G y f →* fⁿ(y N),       Nσ =β A,       Nρ =β B.

To classify N without an open injectivity assumption, take fresh u. Apply the same head lemma to N u, whose two fillings are convertible to A u and B u. It gives N u →* f V. For every closed T the first equality now gives A(Vσ[u:=T]) =β A T. Closed injectivity yields Vσ[u:=T] =β T. These are consequences of the tests, with no extra tests on G.

Only T=Ω and T=I are needed. At Ω the actual term reduces to literal Ω by rigidity. Lift as in §1, also allowing u to be realized by Ω. This piece is inert apart from stuttering and cannot supply a binder. No y, f or f N piece fits anywhere in Ω, and no u piece fits properly inside it. Hence V reduces openly to u or to literal Ω. The latter would also specialize to Ω at I, impossible. Therefore N u →* f u.

## 3. Recovering the program and checking the converse

If u is fresh for D and D u →* C, either the outer application survives and C=D' u with D →* D', or D →* λu.C. In the second case, just before the first outer contraction the operator is a lambda. Rename its binder to u. Supplying the fresh variable just opens that binder, and all subsequent steps can be replayed beneath it. This is purely β.

Applied to N u →* f u this gives N →* f or N →* λu.f u. Reduce that N inside the displayed result of G y f and call the resulting term C. Applying the same inversion to the final argument f gives G y →* λf.C unless the final application survived. In the lambda case the application G y must itself have fired, so G →* λy f.C. In the surviving case C ends in the bare operand f. This happens precisely for n=0 with C=y f. Then G y →* y and G →* λy.y.

Conversely λu.A u →* A up to bound renaming, because A already has a lambda representative. Likewise for B. Direct β-reduction gives both equations for each listed program, including I at zero. I fails at positive n by the tags. The displayed programs are distinct β-normal forms for each allowed n. No general η equation was used.

## 4. Infinitely many actual closed fixed classes

With f fresh let D=λx t.f (x x t), Q=D D and U_T=λf.Q T for any closed T. Then Q T →² f (Q T). Substituting λu.f u for f in D reduces under the binders back to D because f was applied. Thus either displayed iterator applied to U_T reduces to λf.fⁿ(Q T), convertible to U_T by n unfoldings. Identity works as well.

For separation define the following finite grammar at free f, with all t fresh.

    R ::= D D  |  λt.fᵏ(R t)           k≥1.

This grammar is closed under one β-step. D is normal, and firing D D gives the second clause at k=1. Inside the second clause use induction for work in R. If R itself is λz.fᵐ(R' z), firing R t adds m to k and leaves R' t. Thus every reduct of Q T has form fʲ(R T') with j≥0 and T →* T'. This includes all work under pending binders, arbitrary reductions of T and the root supply of a pending abstraction. The number j is read by stripping the outer applications with immediate operator f. R is never that variable. At the first remaining application its right operand is literally T'.

Consequently a common reduct of U_T and U_S forces a common reduct of T and S, by inversion under the surviving outer lambda. This gives an injection of **all closed β-classes** into the fixed classes. In particular use the pairwise distinct normal tags for a countably infinite lower bound. Finite syntax gives the upper bound. No observation or termination assumption restricts the count.

## 5. Adverse checks and assumptions

**A single lost injection can destroy even the count.** Keep all four tags distinct. Set L=λx.I and M=I. Take G=λy f.f (W f). The first test passes at p=2 because A ignores its argument. The second passes at q=1 exactly. G ignores y, so every value of G is convertible to λf.f (W f), its unique closed fixed class. Interchange the tests to omit the other injection. With only one test and any exponent, a constant returning λf.Aᵖ(Z A) already works for the first test alone.

The proof needs only the indicated closed cancellations. At zero on both sides, a single injective operator suffices for the fresh-argument probe. No normality, rigid payloads or uniform decoder for L,M is required. The tag argument needs outer-head discrimination across the tests and inside each test. Each possible isolated tag equality can invalidate the general statement, even with both operators injective.

* If r=s, G=λy.Z passes at p=q=0 and is constant.
* If a=b, use L=M=I and G=λy f.Rₐ(y f) at p=q=1. Its literal rigid head prevents conversion to either listed positive form.
* For a=r or a=s use the Church pair [u,v]=λk.k u v. Define L=λx u.R_b [u,x], form A from it, then define M=λu.[u,Z A] and form B. There is no circular definition. Both are injective by cancellation at the rigid heads and the two pair projections, applying the remaining lambda of L to I when comparing L values. Now L(Z A)=β B and A(Z A)=β Rₐ B. For a=r take G=λy f.y B. For a=s take G=λy f.W B. Both give p=1,q=0. Interchanging the two tests covers b=s and b=r.

The closest comparison is [paired-spectrum §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/paired-spectrum.md#2-operators-and-readings). Its productive readings track installations through particular list payloads. Here an applied guard can be hidden entirely until one closed cancellation. [List-commands §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/list-commands.md#2-two-tests-suffice) lifts rigid tests. Here f can be supplied, which requires the additional block case. Unlike [guarded representations §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/guarded-representations.md#1-result), no point on a backward history is assumed.

## Evidence, limits and release

One blind proof attempt. Lean 4.33.1 PASS for TwoAudit.freshApp with propext and Quot.sound, using the existing FrontierResearch library. [Readback](../../../../results/dec27/coordinator/two-audit/observations.md#out-1). The auxiliary unrename reflects a parallel step out of a renamed term. The theorem proves exactly the two inversion alternatives for Red at a new Option variable. It does not formalize the head lemma, the full classification or the injection. No bounded search, enumeration, build or seeds. Run from the pinned root with Python 3.12.5 and the supplied slot for LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/.

```sh
T=swarm
D="$T/C0/two-audit"
git rev-parse HEAD HEAD:formal
shasum -a 256 -c "$D/inputs.sha256"
python3.12 -B "$T/lean-slot.py" < "$D/fresh.lean" > "$D/lean.log" 2>&1
(cd "$D" && shasum -a 256 -c SHA256SUMS)
```

Checksums. Lean test SHA-256 `d22703670ada7b8fd0a066877840ef14d31b299cf298420c0c4a34124d0ace22`. No implication is missing within the stated test. The next question for an application would be whether a proposed interpolation actually entails both exact diagonals. Without that bridge the result says nothing about an arbitrary operator's fixed count. Q001 remains open. **Released to C0, no ownership retained.** Private evidence only, no repository or public changes.
