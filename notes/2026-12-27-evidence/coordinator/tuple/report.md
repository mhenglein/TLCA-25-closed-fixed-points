# C0/tuple | Independent review of §20.2 | 27 December 2026

**Conditional PASS with one local correction to §19.3.** The two descents in (61) work for every positive finite arity. The perturbation and the remaining cases give (60) for the normal speed-zero list of §§14.1 and 18.2 with (40) and closed diagonal uniqueness. The direction of one blank-removal instruction needs correction. It costs no new assumption. The result gives no exhaustion of the fixed points of the p row.

[Assigned scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8108337855). Base 2d6fe3160a8816a06a16f183d0a870122a509a89. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. C0 screened overlap and public state. I recorded checkpoint.md before tests and first-verdict.md before any outside verdict. No peer report or handoff was needed.

## Exactly what follows

Use finite pure λβ, with capture-free insertion. Let O=⟨p,p⟩, F(v,x)=L(⟨x,v⟩), D(v)=F(v,v), G(x)=F(p,x). For every finite n≥0, let B,T₁,…,Tₙ be finite expressions in the state names alone, with B(pⁿ)=βp and T(pⁿ)=βpⁿ componentwise. Write pⁿ for n separate arguments. Put

    Ψ(B,T) = λr z₁…zₙ.F(B(z),r (T₁(z)) … (Tₙ(z))).

For every closed Y such that Y c =β c (Y c) for every closed c, the closed response x=Y Ψ(B,T) pⁿ satisfies G(x)=βx. Indeed apply the law at the closed Ψ, then supply pⁿ and use both stationarity equations. If x ≠β p then **all** closed G-fixed β-classes together have cardinality ℵ₀. Equivalently, if that total set is finite, every response of the displayed form equals p. There is no open fixed-point law assumed for Y. Nothing restricts arguments to normalizing terms or observationally distinguishable solutions.

## Which implementation supplies the proof

The tuple theorem explicitly inherits §19.3. It uses the two literal halves R₀,Q₀ of §14.1, with the speed parameter zero, I in the delay slot, closed normal E,s,d and normal state representatives nⱼ with nⱼ distinct from n₀ for j>0. The successor normalizes to the next representative. All front and back outputs, including back zero, equal O in β, and p=βL(O). Closed D-fixed points are unique modulo β. The Own row diagonal trial protocol can be installed with those controls by the stated numerical self-reference and linking argument. Printing only O would not itself establish diagonal uniqueness.

Two distinct list properties matter.

* On the first layer, the §18.3 exposure lemma for h(pⁿ)=βp gives either a port zᵢ or λb.zᵢ b, or a finished finite forest. In the latter every original packet becomes O at pⁿ while local binder names remain open. The normal data and state distinction enter here. In the lifted exposure a supplied port can cover the whole index-zero stage, but cannot swallow a positive-index child. The two port terms have separate β-classes in general.
* The scan must work at the **given** reduct, with a proper size decrease. At speed zero the ten front supplies leave the wrapper and tail separate until the last two. A stop with just the tail pending scans the smaller body under its binder, lowering that binder to the wrapper name, then scans the actual suffix separately. A back before its last supply has an operator reaching a binder. After the split its left stage cannot reach a binder, so the two parts reduce independently. Each completed front inserts a blank and moves the old wrapper once. Each completed back adds a blank. The induction of §18.4 therefore reads one actual reduct of each old wrapper, interspersed with blanks. Lowering undoes weakening on the old data and adds no nodes. This argument also applies with arbitrary state names still free. In a one-slot comparison nonblank packets must meet at that same scan position. Peeling the variable head and the Church packet gives a strictly smaller common reduct of their first components. With one blank and one nonblank agreement is impossible. With two blanks equality of the packets is immediate. This also supplies open joint injectivity.

First.lean:29–40 uses the original C021 fixF/fixG terms. FirstLive.compare, Coupled.casesV, Recover.inspect, recover, separate and infiniteIfOther are the closest formal checks. Recover.controller has **one** state and outputs that state. The scalar conclusion (58) uses the original Own row implementation with Full and Only at closed scope. These declarations do not directly instantiate the normal R₀,Q₀ syntax or prove the general finite-tuple exposure. The §14.1 blocks permit the same scan reasoning above. Both the scan transfer and exposure for the named implementation are ordinary dependencies here. The proof does not establish (60) for arbitrary C021 controllers merely from (40) and diagonal uniqueness, or identify the two implementations by β.

## The descent that handles ignored coordinates

For (61) take n>0 and productive M(f),N(f). Each peels by weak head to f M′ or f N′ with the same promise on the tail. Specialize f to the literal Ψ with transition T or S. Fix an actual common reduct Z. In addition to agreement, retain a substitution σ sending **both** current argument tuples to pⁿ up to β such that the two program values after σ are different from p. This holds initially under the contrary hypothesis. It implies the open values differ from p. The converse is unnecessary and would be unsafe.

Factor each reduction at Z into the deterministic weak head prefix and a below-head suffix (WeakHead.factor). Before consuming a state argument there are at least n outer applications. Removing the last n exposes a common reduct of the two operators. After consuming j>0 states there are exactly n−j outer applications headed by the remaining lambdas, including the list lambda. Hence j agrees. Open the n−j pending **state** binders with the same fresh names on both sides. The body is a reduct of

    F(B(x′), M′[T] (T x′))

and its opposite, where x′ consists of the original consumed prefix weakened into that scope, then the fresh names. The suffix operands may have reduced separately. They are never substituted during this comparison. Below-head work under a lambda preserves its outer binder and constitutes an actual reduction of its body. At j=n the body under consideration is Z itself.

Extend σ by sending the new names to p. Then B(x′) specializes to p, and T x′ to pⁿ. The opened list specializes to the previous non-p value by peeling. Its first packet component cannot specialize to p, or the whole list would specialize to F(p,p)=βp. The same holds on the right. Hence the two packets are nonblank already in the open comparison. The scan gives a strictly smaller joint reduct of the next program values, with the extended invariant. The decrease holds even at j=n by the packet projection alone. The node count is measured before applying σ.

This first descent must reach j=0. Apply the equal operators to a fresh tuple z, peel once and cancel F to obtain M′[T](T z)=βN′[S](S z). Sending z to pⁿ preserves the invariant by the same calculation. Start a **second** descent at a common reduct of this new equality. It need not be smaller than the previous endpoint. Now xᵢ≠βyᵢ and the right entry satisfies the property of (61). A stop with j<i would exhibit a common reduct of the separate ith operands. At j≥i the ith entry remains in the consumed prefix under weakening. Conditions 2 and 3 restore the disagreement and property at the next smaller comparison. Infinite descent is impossible. There is only one reset.

**Adverse case.** Take B=z₁, T=(z₁,p), i=2. Every B Tᵏ ignores the perturbation, and T discards its second input. At a stop after one supply the bodies can reduce under the second binder, but the second actual arguments remain separate. After the reset this alone forbids that stop. If both have been consumed, it is the perturbed right transition that preserves the obstruction. The left transition can discard everything in coordinate two. No dependence test on B or injectivity of T was used.

## Perturbation and the use of Y

Take the property “has no closed reduct”. Confluence and preservation of closure make it β-invariant. Weakening cannot erase an original free name. For the literal (54), the tag in Vᵤ(v) remains as a separate last operand up to its last supply. Afterwards the literal old packet retains a reduct of the next call Vᵤ(Dv), even in a blank slot. If a reduct contained none of the tag's free names, scanning would give a strictly smaller such reduct of that next call. Induct on size allowing arbitrary v and the **whole set** of free names of u. This extends Recover.never's single variable argument. In particular 𝒱(u)=Vᵤ(p) has no closed reduct whenever u has none. For closed u, (53) and closed diagonal uniqueness instead give 𝒱(u)=βp.

If Tᵢ is a nonport, prepare its first forest with m old packets. Append m+1 extra children immediately before the final back, each with packet ⟨𝒱(t zᵢ),p⟩. At t=λx.I these are blank openly. At pⁿ they are blank for every closed t. Reverse back expansions from the end to recover Tᵢ in each case. At t=I and any yᵢ with no closed reduct, all m+1 added slots are nonblank. No closed reduct of this forest can exist, since even one such slot would retain free names independently of the fresh forest binders. Any Tᵢ(x) has at most m nonblank slots. Arbitrary substitution acts inside the original packets, not on the closed controls or the fresh wrapper heads. The scan counts positions with multiplicity at a common reduct, excluding equality. This verifies both persistence and separation in every enlarged scope.

The two inert tests Ω and Ω Ω are supplied by the closed law of Y. ClosedChoices.Peel.ofFixed, toBody and peel give productivity at every required peel. Independently, the closed law at **each** Ψ(B,Sᵗ) gives G-fixedness throughout the varying family. Under finite total count Flexible.finite supplies one argument whose response agrees with every fixed response of this map. Thus the two special parameters agree, and (61) forces p. Productivity alone would not justify fixedness throughout this family. Conversely a constant program returning a given G-fixed x can have fixed responses but need not be productive.

## Blank-axis correction and the boundary cases

The sentence at parameter/report.md:1572 about reversing backs for *all* earlier outer children needs repair. After the original blank subtrees collapse internally, a tail of the form

    child(O) (child(A) g₀)

does not allow a direct reverse back on the first child. The suffix is not the terminal g₀. Here child(X) is a singleton of index one with wrapper b X. Instead write H(X,t) for the root stage with that packet and arbitrary tail. The literal front rule gives

    H(X,t) =β H(O, child(X) t).

Use it backwards with X=O once per preceding blank, keeping the arbitrary suffix. Then use it backwards with X=A to get H(A,g₀). This gives R(A,pⁿ)=βL(A). On the other axis the last appended child alone is blank, so reversing the terminal back gives R(O,z)=βB(z). No hypothesis that A is blank is needed.

For a nonport B use the repaired axes in §19.4. Choose simultaneous closed V and T₀ with V=Y Ψ(R(⟨V pⁿ,T₀⟩,−),T) and T₀=F(T₀,V pⁿ). The packet uses the outer V. Setting x=V pⁿ, the closed choice law gives x=F(F(T₀,x),x)=F(T₀,x)=T₀. Diagonal uniqueness gives x=T₀=p. The open axis identifies the operator under Y with the desired Ψ. For n=0 there are no ports. One can simply set R(A)=L(A), since B=βp, and the same closed calculation applies.

If B and every Tᵢ are ports, take a closed fixed point d of v ↦ Y Ψ(B,T) v…v. Unfolding gives d an abstraction reduct by confluence with a list lambda. Therefore λb.d b =βd by reducing d to that abstraction under the binder, with no η. All ports read d there, so d=F(d,d) and d=p. This accounts for every case.

## Limit, checks and release

The first missing implication for an exhaustive count is that an arbitrary closed x=βF(p,x) must be a response of this form. No such representation is proved. In particular the constant program λf z₁…zₙ.x is no witness to the universal closed choice law. The local falsifier for any reuse of the uncorrected cancellation is one old blank before a nonblank last child. The repair above handles every finite prefix. No further variant proposed.

One blind audit cycle, one separate stdin control, exit 0. FrontierResearch.TupleReview.clearPrefix uses no axioms. It assumes the arbitrary-tail front identity over actual applications, uses a function child on terms, and proves removal for every natural prefix length. Instantiate its blank and x with the wrapped inputs b O and b A. It does not formalize the front identity, exposure, the scan transfer or (60)–(61). I read the supplied Lean inputs and left their exact replays to C0 as requested. No bounded search, seeds, builds or repository changes. All C0/tuple paths released to C0. Nothing retained.

### Commands and hashes

    R=swarm
    D=$R/C0/tuple
    P=related/generator/parameter
    git rev-parse HEAD origin/main HEAD:formal
    git --no-optional-locks status --porcelain -- formal .exploration-mode
    shasum -a 256 "$P"/{report.md,Recover.lean,First.lean,Couple.lean} notes/resolution/own-row.md
    cat -n "$P/report.md" | sed -n '553,577p;840,860p;1198,1272p;1488,1723p'
    cd formal
    python3.12 -B "$R/lean-slot.py" < "$D/front.lean"
    shasum -a 256 "$D"/{checkpoint.md,first-verdict.md,front.lean,front.log,report.md}

HEAD and origin/main matched the stated base. Formal and exploration marker clean. Git 2.50.1, Python 3.12.5, toolchain v4.33.1. Slot runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin.

    parameter/report.md  533df63d6a90c9a947269ec39b68876e188ee7de7fd8c119973db02f31a6819d
    Recover.lean         1401e34d0d71dac8316a6e843d13c097d07063e6c5ea96156d4de509c85fab9e
    First.lean           e6c090a43a8efd2ca1c6cc3eb19b9c86314cf50c608d1c8c00651ff420d9005f
    Couple.lean          959d536080909ac5bb1f2514294d947b26cb4538f413bcd3d537d82c661ede2b
    own-row.md           2b5ec181cee0e1bda369710637ee91e29916975ebc032315ead30366151f81e9
    checkpoint.md        da5639fcb62f8882fb418b34cc0e52e1d3908ea6977b530fc5619a9bda0f020f
    first-verdict.md     34ee5b97b20d9a451f8feb3a8c3a4e3faddda5937c8e01af3e52e6a918bc8b1e
    front.lean           38b0eef0d4f5ad7fef6ea14268cc27962959b95e367b7ea09d752b34592bb603
    front.log            d24d4af95766cf4540eb8e82b8207bd19be05e15b78b9d8314d660411203af4d
