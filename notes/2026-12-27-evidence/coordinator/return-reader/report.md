# R4 independent review of the delayed return sequence

**PASS under the stated delay and supply hypotheses. Released to C0.** The extra link forces a fixed class, with separation from the default and P still UNKNOWN. This is the narrow history claim in [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8119658690). All evidence here is local.

## Quantifiers and assumptions

Take the literal five/three list and its protected syntax delivery, Ω = (λx.x x)(λx.x x), [d,y] = λh.h d y, V(d,y) = List([d,y]), F_d(y) = Ω d V(d,y) P and the retained P = B B. Use ordinary approvals at every key, each proving xᵢ =β F_{dᵢ}(xᵢ), printing [dᵢ,F_{dᵢ}^(Nᵢ+1)(xᵢ)] and [dᵢ,b(dᵢ)]. Rejections print I. Assume a computable nondecreasing M bounding the certified input-arm rounds by M(Nᵢ), and approvals at keys β-equal to Dⱼ for unbounded j. The computation of the list and the finite checks is effective. In the Nᵢ=i case the prefix maximum of script lengths works. Keep these premises for the newly installed program too.

For every closed c on the ordinary list there is an effective sequence of closed finite terms with Zₙ =β F_c(Zₙ₊₁) for all n ≥ 0. No two Z's are β-equal. For every set X of closed spellings with a finite C such that each x in X has some y in X with d(x,F_c(y)) ≤ C, no member is β-equal to Zₙ. This excludes every positive period, including for any converted spelling, by taking a finite orbit. On the rebuilt list with the first address reserved for [K,Z₀] and [K,Z₁], use c=K. The predecessor equation persists for every n, the exclusions hold for n ≥ 1 including distinction from Z₀, and Z₀ =β F_K(Z₀). Here the later terms are eventually fixed under iteration but have no positive period themselves.

The price d counts only parallel rounds on the first arm of a join selecting at least one redex for which **one** closing substitution, including surrounding names, makes both halves β-equal to B. The second arm is unrestricted. The imports from the previous work are the protected rectangle and exact-endpoint list extraction, the finite expanded-tree reading, the paired-key lower bound, and heights §§2–3 delivery and code construction. I checked the changed uses. I did not reprove those inputs or run a numerical self-interpreter.

## Construction and the new address

Choose f strictly increasing with f(n) ≥ L(n) = (n+1)(M(n)+n+1). Dovetail accepted scripts and finite reductions of their keys to the normal Dⱼ over j beyond both thresholds, saving the first witness in deterministic order. Unbounded availability suffices. For ordinary v2 all but at most one Dⱼ differ from K, and each such literal default has its one-step script and passes the negative test. This argument uses the Dⱼ of the actual installed B. The choice need not decide whether a particular Dⱼ equals K.

Use the saved address in the earlier two-key edit of a finite reduct of P. Set Sₙ = T_{f(n)}. The edited outer pair key and first Ω argument normalize to the same D_{f(n)} as the original key, so Sₙ =β P. The old and ordinary raw partners give the previous lower bounds. A different edited signal cannot match at the edited packet by distinct normal forms. For the new partner [K,Zⱼ], packet projection first compares the outer key to literal K. Advance Zⱼ on the right by a protected opening. Cancelling the Ω spine compares the second key to that very K, without increasing the left budget. Thus the original crossing bound applies even if the right reductions are different. The appended resetKeys checks this projection for arbitrary j. Consequently both d(Sₙ,P) and d(Sₙ,Sₗ) for l<n are at least f(n)+1, more than L(n) requires. This use only needs the lower bound.

Write u₀=t₀, uₙ₊₁=s(uₙ) without normalization, using the successor of heights §3. Inline with fresh binders

    A = λk t.Ω c V(c,k k (s(t))) Dec(t)
    Zₙ = A A uₙ.

The first operator has two persistent binders. After that supply the next operator has a single binder with an Ω-headed body. Neither can reduce to the normal B with one binder and neutral variable-headed body. These two root contractions are protected. They leave exactly Ω c V(c,A A (s(uₙ))) Dec(uₙ). Normalize only the index in the decoder and use the protected Raw delivery to Sₙ. Identity and two-binder protections suffice, including below surrounding binders. The list argument still contains literal Zₙ₊₁. Congruence with Sₙ =β P proves the predecessor equation. In particular no protected path from Sₙ to P was assumed.

In the ordinary case the decoder can refer to the fixed list externally. In the linked case, fix program indices for both sides and Dec simultaneously as in heights. From putative indices one can first form the Raw templates, list, B, P, F, default, A and Z₀,Z₁ **as syntax**. K is fixed independently. The reserved address quotes the two finite words and need never evaluate Dec. Ordinary checks use bounded finite trees, including for words that quote the programs themselves. At the fixed indices those side computations terminate independently of decoder totality. The unbounded approvals then justify termination of each decoder search. To construct the edited word one can even search finite reduction traces up to the prescribed delivery, whose existence follows from the actual accepted script and the protected print construction. No use of distinctness or a decision of β-equality is required. This is ordinary computability reasoning conditional on the specified effective inputs. The changed program need not have the same literal B or approved scripts as the old one.

At the reserved address put l=[K,Z₀], r=[K,Z₁]. A back expansion on List(l) and a front expansion on List(r) deliver the common body A₀(l,J₁(r) G₀) in heights notation. Thus V(K,Z₁) =β V(K,Z₀). Applying this to the predecessor equation at zero gives fixedness without first assuming either input fixed. It does not cancel List.

## Strongest adverse tests

Consider a finite comparison at n against a family member, any default, an approved branch F_{dᵢ}^m(xᵢ) with Nᵢ ≤ n+m, or an earlier Zₗ. A comparison from that opponent to its next Ω field costs at most M(n)+C. The critical positive-m transition is literal and preserves Nᵢ ≤ (n+1)+(m−1). At m=0 the bound is available because Nᵢ ≤ n. Defaults unfold for free. Earlier Zₗ exposes Sₗ and advances to l+1<n+1. The other terminals are P. There is no key uniformity requirement.

Combine comparisons in this order by the directed triangle, advance the left to its field and split at Ω. Before any switch the terminal forces L(n) ≤ h+M(n)+C. Projecting the lists with that same budget produces either the old right input or a raw. Protected delivery on the right rules out I and permits packet projection. A new trial starts at n+1 with m=Nᵢ+1, so even Nᵢ=35 with M(j)=2^(j²) cannot invoice its submitted comparison until index n+37 if followed continuously. Switching again restarts the same invariant. For a direct challenge against a bare approved xᵢ with Nᵢ>n, its proof may indeed exceed M(n). But xᵢ =β F_{dᵢ}^(Nᵢ+1)(xᵢ) by approval and congruence. Any proposed β equality therefore supplies a finite comparison to the eligible branch by confluence, possibly at a much larger starting h. The universal finite-budget argument still excludes it. This avoids charging that conversion as free.

After t moves from s the budget is at most h+t(M(s+t)+C). Set t=h+C and n=s+t. The next comparison would require L(n) ≤ h+(t+1)(M(n)+C). The gap in the opposite direction is

    s M(n) + (n+1)² − (t+1)C − h ≥ (t+1)(h+1) − h > 0.

This also covers h=C=s=0. Only a finite iteration of the existential move is needed for each initial h, so no policy or bound on the number of switches is needed.

At the special address the next opponent may have index 0 or 1. Both are strictly below n+1 for n≥1. At n=0 the second choice gives 1=1. The later terminal estimate would then demand a positive lower bound on d(S₁,S₁)=0. This is the exact failed implication. The appended resetBoundary formally shows that Real together with the link forces start>0. The lower bound on edited signals survives this address, while the strict earlier-index invariant stops at zero.

## Evidence and limits

One focused review cycle. The plan-only verdict and checkpoint preceded the proof. Base HEAD and origin/main were 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. All 12 immutable hashes passed before and after. The initial verdict SHA-256 is f5e2c7372a797d917d20f2ff007ff842ee35defd5384a7ceb24111c2fec95518. Return.lean SHA-256 is 6ad2ff48270d99c30aad22f82973262549d8759668afac19f26e1a84b000b104. All 17466 supplied bytes prefix Replay.lean, SHA-256 91b95d7a80153edd73abb7946597407489f8c5b0690f263b0e9e9c08c5d7177d. The independent literal.py digest is 73a18e6959861403ce4ec41ac1c13868a5f24c70728cbf6b4730c2db42e0a8e9. Full paths and hashes are in inputs.sha256 and outputs.sha256.

* Lean 4.33.1 via the shared stdin slot from formal, LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin. The first run checked the supplied code but failed on my extra explicit argument to Beta.refl. attempt1.lean and attempt1.log preserve it. Correcting that call gave PASS, with no sorry. PaidMarker.Stage.fails, distinct, noCycle, resetKeys and resetBoundary use propext and Quot.sound. resetPoint uses no axioms. Replay.log records the actual Real, At, Family and theorem types. Real assumes list reading, protected delivery, fallback, approved budgets, protected unrolling, both price bounds and signal equivalence. resetPoint additionally requires the list equality. The numerical installation and the discharge of these interfaces are ordinary arguments.
* Python 3.12.5 deterministic, no random seed. Supplied controls.py passed 481536 transitions and both negative checks. Its range starts at one. Independent literal.py checked six unnormalized indices, closedness, both supplies, wrong successor and decoder, and the five/three reset calculation with wrong orientation as a negative control. It uses opaque K and three program symbols at the delivery boundary, with the supplied delivery equations substituted only at the two exposed slots. It also checked the expensive switch at starts 0,1,7 and both reset choices for n=0 through 11. These finite checks cannot prove the universal claim.

Replay from the pinned project using the existing compiled library.

    T=swarm
    D=$T/C0/return-reader
    W=$T/C0/return-history
    git rev-parse HEAD origin/main HEAD:formal
    shasum -a 256 -c "$D/inputs.sha256"
    python3.12 -B "$W/controls.py"
    python3.12 -B "$D/literal.py"
    python3.12 -B "$T/lean-slot.py" < "$D/Replay.lean"
    (cd "$D" && shasum -a 256 -c outputs.sha256)

The paired-key result produced high-cost spellings of P. Here their ordered prices exclude uniformly bounded incoming families along an actual backward sequence, despite arbitrarily costly delayed approvals. This argument requires the given delay envelope. The first unresolved question is whether the linked Z₀ is distinct from b(K) or P. A next falsifier for a proposed separation is a join following the special back to exactly Z₁, where the present estimate cannot apply. No zero-delay extension, full class count or exclusion of divergent indistinguishable fixed classes follows. Q001 remains open. No build, main edits, publication, or other work. All private review ownership released to C0.
