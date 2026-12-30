# S26-2040/R3 | Tester and total count | 26 December 2026

**Conditional PASS.** For the archived stream key there is a closed six-input tester with LB's exact law. Given the hypotheses below, one closed Q satisfies, for **every** closed u,z,

    Q u z =β z  iff  (u =β P and z =β P) or z =β b(K).                 (1)

Hence if P ≠β b(K), the rows are precisely S(Q P) = {[P],[b(K)]} and S(Q b(K)) = {[b(K)]}. This is C027, including its upper bounds. It gives all positive finite counts conditionally. It supplies no installed example for Q001. In particular S(H K) may have any number of additional classes.

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8102794650) under [#140](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8102786116). Read-only main 779e9762f19ac47d5ebc4315a6453ad8c396325a, archive dce106aa6728b43870783176c4d4f3ebb250bf59. The first assessment in checkpoint.md precedes comparison with prior reviews. I used the LB interface headed “Interface for R3” in ../LB/checkpoint.md. Its initial version stated the goal only. The later version specified a six-input E and proposed a separate literal list.

## Dependency audit

Throughout, equality means finite β-conversion on closed terms. No η, normalization assumption, observation test or restriction to generated fixed points is used. Put A=P and B=b(K). H is the binary abstraction of F, distinct from the temporary head abbreviated H in retained-key §1.

| Premise or inference | Status | Evidence and scope |
|---|---|---|
| One K fixed before H, with a closed E for the disjunction of three β-equalities | PROVED for the archived choice, ordinary argument below | nested-lists §§1–2 and joint-images §2. The private Lean test takes this law as an assumption. |
| An external predicate, a timeout or analysis of an unquoted argument suffices as E | INVALID | Finite syntax checks run on generated codes only. The closed classifier supplies the equality law. |
| Same law for LB's proposed literal List(I) | ASSUMED for that installation | Different classifier. A transfer from the archived key by name alone is invalid. See the exact check below. |
| Every closed off-key solution equals b(c) | ASSUMED here | heights §2 gives the ordinary derivation conditional on exhaustive literal certificates and successful links for the same installed H. No off-key test runs inside q. |
| H K fixes P | PROVED for the stated templates | The retained-key head calculation below applies to heights §2. Matching the installed templates remains necessary. |
| H K fixes B | PROVED for the stated b | Unfolding works for every c with the very same F. |
| P ≠β B | ASSUMED, open here | Needed for two distinct classes. No inference from bounded non-merger. |
| Closed q and Q, both inclusions of (1) | PROVED conditionally | Explicit construction below and private Lean check. No upper bound on S(H K) assumed. |
| C027 amplification | PROVED conditionally on the rows and separation | Spectrum.Rows, Spectrum.classify, Spectrum.distinct, Spectrum.every. No retraction, cube law or period premise is needed. |

## Building the tester without quoting a live input

Use Church pairs [x,y] = λs.s x y with fresh s, projections L,R and I = λx.x. Define on **every** closed w, without requiring a well-formed stream,

    cell(j,w) = L (R^j (R w))
    W(w) iff ∃ j ≥ 0, L (cell(j,w)) =β R (cell(j,w)).

R^j is j applications of the second projection. A witness consists of j and finite reductions of the two projections to a common term. Confluence gives completeness even for divergent terms. Congruence and transitivity give β-saturation in both directions. Take w₀ = [I,[[I,I],I]]. Its cell zero suffices.

Here is the concrete bridge to the internal search of joint-images §2. On generated syntax x of w, split a certificate into a depth tree d and a comparison script s. Build syntax of R w, then apply the closed operator ρ = λt.R t exactly depth(d) times using Histories.powerBuild and powerCode. Apply L to the result to obtain a cell code. Build the two projection codes by application to the respective fixed Church selectors. Feed their paired codes and s to Histories.comparison.verify. Application on syntax is Data.D.p. Pairing, projections, constants and composition are Data.Build operations. Every j occurs by depthUnary. The extra ρ contractions preserve precisely the desired comparison by β. The correctness equivalence of comparison gives Histories.Search W. This instantiation is ordinary reasoning using the library, not a new compiled declaration.

For clarity, the one-block construction enumerates trees and certificates, checks the **generated** representative, returns that interpreted term on success and w₀ on failure. Interpret.covers supplies a representative of every closed class, EnumData.covers supplies each tree/certificate pair, and saturation carries the witness property to equivalent representatives. Data.buildSound realizes the finite code computations. Each level links its output to level zero's output. Every edge stays in W and every W class is connected to that common member. Links.realize and Links.least give both directions of the exact kernel, as packaged by JointImages.Block.menu and partition,

    C x =β C y  iff  x =β y or (W(x) and W(y)).

Set K = C w₀. Thus C w =β K iff W(w), including the case w =β w₀ by saturation. This K depends on the fixed classifier and witness only. It can be fixed before the trial list, H, b, P or any separation proof. The classifier's own enumeration is independent of those choices. There is no claim that an arbitrary closed key works.

For a closed functional G write fix(G) = (λt.G(t t))(λt.G(t t)). With six bound inputs a,d,c,f,g,h form the term

    S = fix(λs.[[a,d],[[c,f],[[g,h],s]]])
    E = λa d c f g h.C [I,S]                 (inline S under the binders).

At j=0,1,2 the cells project to [a,d], [c,f], [g,h]. Three tail projections give back S in β. Induction on j in steps of three proves that there are no other cases. Thus

    E a d c f g h =β K  iff  a =β d or c =β f or g =β h.             (2)

The constant stream gives the archive's single equality test. For a general saturated c.e. predicate on a tuple, joint-images §2 first uses the inhabited block “first projection equals I or the predicate holds of the second projection”. Comparing a distinct tag carrying the tuple with the I-tag dummy rules out input equality by projection and realizes that predicate by one equality. The fixed stream tester can then test that equality at K. Only (2) is needed here. There is no Boolean decision procedure in this construction. The syntax verifier receives no code of the live argument.

## Closed terms and the two inclusions

Use literal insertion with fresh names. With V and P as in retained-key §1 / heights §2,

    F_c(z) = Ω c V(c,z) P                 H = λc z.F_c(z)
    R_c = λt.F_c(t t)                     b = λc.R_c R_c.

Then b c → R_c R_c → F_c(R_c R_c), giving H c (b c) =β b c. At K this is B. To avoid a name collision write D₀ for the normal half called B in retained-key, so P=D₀ D₀. Its first contraction gives (D₀ M D₀ D I) P. The operator reduces via M M M D I (M M) D₀ D I to D I (M M) D₀ D I and then to I δ δ Kᴵ Vᴵ(K,D₀ D₀). Replacing the guard I at each translated application restores the literal application by structural induction, leaving the inserted self-application untouched. The terminal P is still present. Thus P →* Ω K V(K,P) P = F_K(P). Neither calculation uses separation.

Off key the exact required implication is c ≠β K and H c z =β z ⇒ z =β b c. In heights §2 confluence supplies a finite literal certificate at that spelling. No bounded positive key comparison can hold there. Under complete indexing and correct delivery, the front iterate v is β-equal to z, and the link identifies List([c,v]) with List([c,b c]). The two F outputs agree by congruence with the same terminal P and fixedness gives z =β b c. No cancellation of List is needed. This is the dependency on installation, not an independent verification of its compiler.

Now inline these closed terms,

    G = λr u z.E [u,z] [A,A] z B z (b (r u z))
    q = fix(G)                            Q = λu z.H (q u z) z.

For arbitrary closed u,z put c=q u z. One unfolding, (2) and pair projection in both directions give

    c =β K  iff  (u =β A and z =β A) or z =β B or z =β b c.          (3)

The last alternative alone implies c =β K by the reverse implication, hence b c =β b K by congruence. Therefore z =β B. Conversely either of the first two alternatives already forces the key. This simplifies (3) **even before fixedness**. This use of b is literal. An unrelated selector at K cannot be substituted without proving agreement.

* Upper inclusion. If Q u z =β z then H c z =β z. Were c off key, off-key coverage would give z =β b c, contradicting (3). Thus c =β K and the simplified test gives the right side of (1).
* Lower inclusion. Either alternative on the right of (1) gives c =β K. Then H c z =β H K z =β z by the corresponding special fixedness and congruence. This also covers every β-alias of each witness.

At u=A the alternatives give exactly A and B. At u=B separation rules out the first, leaving exactly B. If A and B merge, (1) still holds but gives a singleton in each row. C027 encodes length n words by Church pairs ending in I. The step equation forces every fixed term to have a first letter and a fixed continuation, and conversely every permitted pair is fixed. B forces the all-B continuation. Starting at A gives precisely A^j B^(n−j) for 0 ≤ j ≤ n. Projection separates different cuts. The empty word gives one class.

### Falsification and closest results

A third H_K class fails the simplified test for every u, and cannot survive at an off-key c either. Divergence changes no implication, even if a candidate agrees with P on every finite observation. For c = (λt.K) Ω or any arbitrarily delayed β-alias, the on-key proof applies by congruence. A failed bounded join search cannot justify c ≠β K. These are universal deductions. No bounded search or negative inference from a miss was used.

The archived exceptional-row argument permits a more general searchable cover. This audit specializes it to the actual b and obtains (2) directly from nested-lists §2, avoiding any premise that a different fixed-point combinator gives the same B. JointImages.Rows.simultaneous proves intersections with another equation, with each individual row infinite. It cannot replace (1). JointImages.Main.equation takes Search and ClosedUnder. JointImages.Test.classifier concerns its own accept predicate. Neither identifies LB's literal key with the stream key. The private check adds the actual q and Q implication to Spectrum, without adding any library declaration.

## First unresolved application and release

For LB's separate tester list T, the first check is the exact law

    T(pack(a,d,c,f,g,h)) =β T(I)  iff  a =β d or c =β f or g =β h.

For sufficiency require a level linking the live tuple's class to I for every positive tuple. For necessity, after any common reduct, the surviving old wrapper on the tuple side must match on the I side either I (impossible for a genuine nested Church pair by the fresh variable head and arity) or a print β-equal to a positive tuple. Projection then gives a true disjunct. The missing installation check is that this origin argument covers every unfinished reduct of **T(I)**, including pending supplies and fillers, with the actual printer and corrected tail application rule. A lemma stated only for pair inputs needs this instance justified. This is a proposed test for C0/LB, not a finding that T fails. Replacing K after installing the trial list would change the program. Even with (2) established for its chosen K, LB still needs off-key coverage and separation for one and the same installation.

Attempt 1 gave a decisive conditional result. No further variant, implementation or search started. All R3 paths released to C0. No ownership retained. Private drafts only, no repo or public changes.

## Checks and provenance

The dispatcher checked issue and branch overlap. I checked active T3 titles, the LB handoff, the closest archived argument and the pinned definitions. HEAD and origin/main both matched the base. HEAD:formal and base:formal both gave 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. No tracked changes in formal or .exploration-mode. The selected formal sources below had no diff between the archive and base. Git 2.50.1, Python 3.12.5, repository Lean toolchain v4.33.1.

    git rev-parse HEAD origin/main HEAD:formal
    git --no-optional-locks status --porcelain -- formal .exploration-mode
    git show <revision>:<path>
    git diff --stat dce106aa6728b43870783176c4d4f3ebb250bf59 779e9762f19ac47d5ebc4315a6453ad8c396325a -- formal/FrontierResearch/{JointImages/,Links.lean,Spectrum.lean,Histories.lean,Interpret.lean,EnumData.lean}
    D=swarm/R3
    cd $REPO/formal
    python3.12 "$D/../lean-slot.py" < "$D/private-test.lean"
    shasum -a 256 "$D/private-test.lean" "$D/lean.log"

Lean stdin via helper only, LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin. First invocation FAIL due to namespace and infix syntax. Corrected invocation PASS, exit 0. No changes to the mathematics. The file imports only FrontierResearch.Spectrum. Reading back FrontierResearch.R3.audit, the five hypotheses are (2), off-key coverage, the two K fixedness equations and separation. H,K,A,b,E have type Closed. The proof constructs q and Q via actual binders and pointFixed, proves (1) locally, then returns ∃ Q, Rows Q A (b K) and the Exactly count for every n+1. Exactly quantifies over all closed X. Reported axioms for audit are propext, Classical.choice, Quot.sound. Spectrum.every uses propext, Quot.sound. The classical case split on β is in the proof only. No builds, full replay, repository tests or publication performed.

SHA-256 digests

    private-test.lean  f2be8a4f405bd77ccbf44259d83feeecf7f48118db807c4eabe332bec7ef8420
    lean.log           d8958cbc83dfdc61e22122b69db4d5327b607310832bb48497d1a2fe2e896320
    helper             0b8af34af0d6f628b9e536da68be2e3b214df8a08f2389e8649a0f950058ae52
    LB checkpoint read 7fd94768d0a4450c0bdcb04509de84faf840b1b0cde843da7db12fcaacbf763f

Git blob IDs

    base notes/resolution/retained-key.md §1  9ae54d6de9a129d3e5ed4d6ae547f5a76ddb8a6a
    base notes/resolution/heights.md §§2–4   bf9ae75273b263d6d12cde1b492f6bc8eeee7ed4
    base research/claims/C027.md              1725c05a13dd5ec833b18a79c31773b7644e731e
    base formal/FrontierResearch/Spectrum.lean 4bef4f6d07feae24379b3c035ccc553aed24d30a
    base formal/FrontierResearch/Links.lean    d4e813342c1e0c24f9b3294745ff90192bb83a43
    base JointImages/Block.lean                e5f2ec5d63c539a25c81787cff982d8519299186
    archive notes/nested-lists.md §§1–2        5aef2a6aec8c969322ab516fb734f36d0f31b9f6
    archive notes/joint-images.md §2           55e86811feee192f103b8edbf76e7f4c05b10560
    archive notes/exceptional-row.md           9c3fd7eb9918704f89627cc17402d4430af6d928
