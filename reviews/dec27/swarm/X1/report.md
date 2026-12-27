# X1 to LX via C0 • S26-2040 • 26 December 2026

**Verdict.** Two genuine fixedness proofs do not justify replacing a differing occurrence by a free parameter. Even one literal hole, no evaluation of the supplied argument in either proof, and a finite list of successful tests do not suffice. The missing step is agreement of the *marked* endpoints after the two reductions, or another proof covering every closed substitution. I found no derivation of that step from a finite cover of all fixed classes. Q001 remains open.

Read-only review of 779e9762f19ac47d5ebc4315a6453ad8c396325a, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Private ordinary arguments except the scoped Lean checks below. All equalities are finite λβ modulo bound names. S(F) counts every closed fixed β-class. The tests do not identify terms on the basis of observations.

## 1. What two proof scripts would certify

Let M(z) be a finite term with no free names except possibly z. Work with the literal expressions F(M(z)) and M(z). A script is a sequence of addresses of actual β-contractions, including under binders. Apply each script to its respective open expression with z inert. This allows copying, moving, applying and erasing a hole, but never contracting a redex supplied by its filling. It includes the case where the sole input hole gets duplicated.

**Two-instance criterion.** Suppose the *same pair* of such scripts gives syntactically matching endpoints at two syntactically different closed fillings a and b. Then the scripts join the open equation. Conversely an open β-equality supplies such a pair by confluence, working at every closed filling.

Indeed substitution commutes with every indicated contraction. Let P(z), Q(z) be the two open endpoints. If they differ, take a first mismatch in de Bruijn syntax. Different fixed constructors or bound indices cannot match. A z facing a proper context containing z cannot match at any finite filling, by size. A z facing a z-free subtree forces that single literal filling, or is impossible if the subtree uses an enclosing binder. Two distinct closed fillings exclude every mismatch. This also shows that a given nonmatching open script pair can accidentally join at most one syntactic filling. Separate scripts at a and b do not have this consequence. A final conversion depending on the filling counts as part of the proof.

Thus to test a proposed replay, keep the input occurrence marked through both paths and check literal agreement before filling. A successful replay plus two inequivalent values gives the requested e = λz.M(z). A failed replay only rejects those scripts. Pointwise fixedness at all closed terms need not be supplied by an open proof. No ω-rule is used.

## 2. Attempt 1 • actual C022 and C007

Let C = Canonical.outer (Canonical.data m) for an enumerating menu m. Write [v] = λk.k v and C x → [L(x)] as in Canonical.expose. Take the actual dual body R(x) = L([x]), and D = λd t.R(d d t), with R expanded as a body. Then E(t) = [D D t] has one literal tag. The two reductions are

    C(E(t)) → [L(E(t))]
    E(t)    →² [L(E(t))].

They work under the box without touching t. At wᵢ = witness i, Canonical.distinct separates the results. This is the already known arbitrary-tag escape (A055, DuplicationGroups/Escapes.lean), not a new count. Conversely every closed choice Y with the open FPC law Y f = f(Y f) at fresh f has the *same* value at C by Canonical.same. A program returning only such choices applied to C cannot separate even two values. Fixedness only at C does not imply the open FPC law.

For any F, use C007's actual intermediate operator H = AllPoints.transform F, U = W W there, and ⟨a,b⟩ = λk.k a b. Then

    H x = ⟨U, x (λu.F)⟩
    H ⟨a,b⟩ = ⟨U,F b⟩
    ⟨a,b⟩ fixed by H  iff  a = U and b fixed by F.                (1)

Apply the two projections to cancel fields. Every fixed x is a pair by the first line, so nothing else is discarded. The final normal C007 encoding also preserves and reflects fixedness on packed arguments by Factor.readPack, packRead and cancellation of pack by applying I. Arbitrary fixed representatives there have the form pack(read x) up to β. There is no assumption of a global inverse.

At F = C put B₀ = λx y.x, B₁ = λx y.y. Compare the following two closed programs.

    g = λp.⟨U, E(p w₀ w₁)⟩
    h = λp.⟨p U U, E(p w₀ w₁)⟩

At B₀ and B₁ they agree respectively with the same two distinct fixed pairs. For any closed p, g p is fixed. By (1), h p is fixed **exactly** when p U U = U. At p = Ω wₙ with Ω = (λx.x x)(λx.x x), p U U never reaches a binder whereas U unfolds to a binder. Confluence separates them. The projections in the first field had used p as a redex head. The simpler selector λp.p X Y already fails at this p for C and H, since their fixed representatives all have binder reducts. Neither failure proves the absence of another program. In fact g succeeds.

## 3. Attempt 2 • removing all demand on the hole still fails

This test isolates the other failure, a match to a literal generated by the operator. Let A = (a₀,…,aₙ₋₁) be any nonempty finite list of closed F-fixed representatives, allowing repeats. There is a concrete closed J with

    J t = J a₀  iff  t = aᵢ for some i.                             (2)

Use the C021 Stages.classifier with n-ary selectors πᵢ = λx₀…xₙ₋₁.xᵢ, initial index π₀, s = λq.q π₁ … πₙ₋₁ π₀ (one argument π₀ when n = 1), d = λq.π₀ and enumerator λq.q a₀ … aₙ₋₁. The entries cycle through the list and every partner reduces to a₀. Links.realize gives inclusion. For the reverse use Links.least with the equivalence “β-equal or both in the β-saturation of A”. It contains every link. There is no Boolean decision procedure here.

Now put r = λv.v B₁ and define the following actual terms using Church pairs.

    G = λv.⟨J(r v), F(r v)⟩
    e = λt.⟨J a₀, t⟩

The displayed body of e contains **one** occurrence of t. Direct reduction and cancellation show

    G(e t) = ⟨J t,F t⟩
    G(e t) = e t  iff  [t] belongs to A modulo β.                  (3)

The last step uses that every listed input is fixed. Further, the *whole* S(G) is in bijection with S(F) by u ↦ ⟨J u,u⟩ and r. Indeed every fixed v equals ⟨J(r v),F(r v)⟩, so r v is fixed and determines v. Conversely every fixed u lifts, and the second projection recovers it. This treats divergent representatives equally. As programs the maps also transport everywhere-fixed families in both directions and reflect distinctions on those families.

Two uses of (3) must be distinguished.

* Unconditionally choose F = I. Any preselected finite tests, including any finite collection of divergent inputs, can be in A. The successful outputs are distinct whenever their inputs are. Yet the fixedness domain of e is exactly the finite promise. Choose a fresh Ω wⱼ outside it. Such a j exists because their only contractions reproduce themselves and their normal arguments differ. S(G) is infinite. For the concrete two-test case choose A = (I, λx.x x) and Ω I as the miss.
* Conditionally take the hypothesized complete finite list for F. Then e at the listed inputs reaches **all** fixed classes of G. It still fails on every off-list class. The same count is retained. This conditional statement neither exhibits such an F nor refutes the implication asked in the brief. It shows why even surjectivity on a complete promise gives no license to extend *this* interpolant. Wrapping G by the actual C007 transform and e by t ↦ ⟨U,e t⟩ leaves (3) unchanged by (1).

**Where the proofs break.** For F = I and literal t = aᵢ, no supplied t has to be evaluated, even if aᵢ is divergent. In the proof of J t = J a₀ use the common first i advances of Links.lower/advance. At level i on the t side expand the final Gᵢ auxiliary as in Links.meet. On the a₀ side take the ordinary advance. Ignoring the common surrounding stage syntax, the two ordered payload pairs are then

    (t, partnerᵢ)       versus       (entryᵢ, a₀).

Reduce just the generated partner and entry by the finite selector computations to a₀ and aᵢ. These are forward paths, requiring no reductions in the supplied t. The payloads match literally at that input. With z fresh, the same paths compare z to the printed aᵢ. The chosen level changes with i. In the second field I t contracts to t without inspecting it. Thus the original hole survives and is never called, yet these proofs do not join with a free parameter. The failure is independent of head demand. For arbitrary F the second field also needs the supplied fixedness proof.

## 4. Decision and comparison

The first unresolved implication is from a finite cover and distinct fixed proofs to a nonconstant context with either a common open join or pointwise joins at **every** closed input. Only after these conditions hold does the β range property contradict the cover. No claim follows from a finite image on tested inputs. The converse logical scope matters too. Under a finite non-singleton hypothesis the requested existence implication is as hard as excluding that hypothesis, since once excluded it is vacuous.

A005 puts a distinguished join in a surviving auxiliary position. Here one can point to the original hole and never call it, yet the opposite side prints its filling. C021 supplies the exact kernel. The extra calculation is (3), a one-hole failure with transport of the entire solution set. A120 recovers open equations from bounded joins on arbitrarily large rigid markers. Section 1 instead needs two fillings with the very same exterior scripts, with no numerical cost bound. The rigid-carrier note §§1,4,5 already rules out a general requirement to connect prescribed endpoints without finiteness. Take two disjoint productive components for B from singleton source operators. A B-fixed family hitting either such point stays in its component and hence is constant. This does not exclude other B-fixed families.

**Next test for C0.** Use A073's single adversarial input Z under the finite hypothesis (Flexible.finite). Every closed h hitting two different fixed classes must miss fixedness at this same Z. For any suggested interpolation, ask specifically for paths at Z and one other input with distinct fixed outputs, even allowing the program to depend on Z. Track whether the residual of Z is matched against a generated literal or a corresponding residual. Producing those paths for the A073 witness would already contradict finiteness. Merely changing the finite probe list is defeated by (3). No new implementation proposed.

Two mathematical attempts, stopping at the targeted falsification. No bounded search or negative inference from a timeout. No independent proof of Q001, no new project claim, no publication.

## 5. Evidence and release

Read pinned sources via git show and git grep. HEAD and local origin/main both equalled the pin. The formal subtree matched and git status --porcelain -- formal was empty. Existing compiled library, toolchain v4.33.1, Python 3.12.5, Git 2.50.1. No build. The helper used LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/. The first run failed on the unqualified name renInj. Qualifying Generator.renInj repaired it. Only the corrected input passed, exit 0.

    B=779e9762f19ac47d5ebc4315a6453ad8c396325a
    D=swarm/X1
    git rev-parse HEAD origin/main HEAD:formal
    git status --porcelain -- formal
    git show "${B}:formal/FrontierResearch/Canonical.lean"
    git ls-tree "$B" -- formal/FrontierResearch/{AllPoints,Canonical,Head,Links,Stages}.lean
    python3.12 "$D/../lean-slot.py" < "$D/private-test.lean" > "$D/lean.log" 2>&1
    shasum -a 256 "$D"/{private-test.lean,lean.log,checkpoint.md}

X1.duoEq, X1.fields, X1.raw, X1.E, X1.tagFixed, X1.test and X1.apartTags are private only. The test checks (1) specialized to the arbitrary-tag escape after proving (1) generally. Separation assumes a Choices.Menu, supplied by Choices.enumerate in the library. X1.test uses propext and Quot.sound. X1.apartTags also uses Classical.choice. No added axiom or placeholder. The two-instance argument, divergent test and C021 construction in §3 are ordinary reasoning, outside this stdin check.

    SHA-256
    private-test.lean   1e383e61ceb0aa630fd5362d1cc6d7e4c55d178b75afa6c0705f779287db35f4
    lean.log            88f69215480d237d1ad830c15599bbe5c2f389b0a66e8c68591cb10aa1382caf
    checkpoint.md       a36e133d4b9c8e1219f8c1c4e018c6ed07467111022154227fee5b436ea11e41
    lean-slot.py        0b8af34af0d6f628b9e536da68be2e3b214df8a08f2389e8649a0f950058ae52
    AllPoints.olean     a0d7179740bf2a55023d369bc5a54dae5e18c5f15d2163387a086ea3039b9e26
    Canonical.olean     e8cb1f48b3dd1d6cb14cc85e7c8752270a7774760260668e46e77ad2086b81af
    Git blobs
    AllPoints.lean      0dcd747bd23a83b841a648dbd650a345cdfae004
    Canonical.lean      152dddd07b369efac204e63ed5cd06e8e5016fe9
    Head.lean           3a4a5daa06b27343ed9fcb967f872e390c00dbc6
    Links.lean          d4e813342c1e0c24f9b3294745ff90192bb83a43
    Stages.lean         3e442467c74c191da503f16c0e673f577540223d

Release all X1 scope to C0 for LX. Retain no path or issue claim. Local drafts only, no changes to main, shared sources, issues or external services. Public handoff belongs to C0.
