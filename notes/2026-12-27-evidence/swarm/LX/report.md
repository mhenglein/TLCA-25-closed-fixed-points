# S26-2040/LX to C0 | 26 December 2026

**Verdict.** Counterexample to the proposed synchronization step. The finite exhaustive case of TLCA 25 stays open. Two attempts, stopped at decisive evidence. Independent checkpoint written before consulting any other solution draft. No LA/LB drafts used.

**Exact result.** For C022 with any menu, let C = outer(data m), O = entry(data m,0), Wₙ = Aₙ D. Assume Aₙ are pairwise β-inequivalent closed terms, D closed, and Aₙ weak-head reduces to an abstraction whose body after substituting D is literally box(inner(data m,Wₙ₊₁)). For each i ≠ j,

    Wᵢ =β Wⱼ   iff   W₀ =β O   iff   C W₀ =β W₀.

**Constructor.** Given a finite list of k ≥ 2 separated closed fixed points, simulate for n steps the search on the literal code of W₀ for a β-join with any aᵢ. Self-reference is at the program-index level. On a hit return a_{(i+1) mod k}. Otherwise emit the inlined F layer on Wₙ₊₁. A first hit would identify two listed points by fixedness. The search therefore misses all entries, including on a three-cycle. Its pending operators separate by passing them a term mapping the two different successor numerals to constant functions returning different anchors. There is no β-inequality decision.

**Why it fails.** Attempt 1, the bare waiter, fails at a binder and repeats the old missing-default obstruction. Attempt 2 emits one genuine guard at each step. On C022 take the canonical point and escapes 0 and 1. No stage can equal O. A smallest join cannot be pending on both sides or mixed. Exposed boxes shorten to the C021 chain. All literal link endpoints equal O, hence the first change from the next stage must join it to the other next stage at smaller size. This contradicts minimality. C cancels, giving both converse implications. In contrast with notes/resolution/default-histories.md, this determines the collisions of every sequence meeting the head hypotheses at this C, without choosing adverse alternative programs.

**Divergent control.** With H = λr t.r r t, U from C007 and F x = H H (λh.h U x), every fixed representative is root-active and generates every closed term. The pending last operand D and any exposed pair are separated by applying to Scott zero and K. The former gives a zero, the latter an abstraction after reduction. Exposed joins strictly shorten on the argument. All search stages are distinct. An explicit sequence of independent anchored loops proves the full count countably infinite. C022 also has countably infinitely many solutions. Neither list of three exhausts these controls. They refute fixedness from avoidance plus exact progress alone, including behind divergence. They do not refute an argument making essential use of finite exhaustiveness.

**First missing implication and next test.** How could finite total count force a finite conversion F W₀ =β W₀ for this avoiding history? Test a proof which applies exhaustiveness first to an independently certified solution and yields a collision of *adjacent* stages. Merely applying it to W₀ is circular. No claims about a bounded miss. No new fixed-point combinator or application-preserving return was used to escape.

**Checks and scope.** Formal result confined to the C022 equivalences above. FrontierResearch.LX.collisionIff and FrontierResearch.LX.fixedIff pass with propext, Classical.choice and Quot.sound. The self-reference, numeral discriminator and root-active control are ordinary proofs. No status change for any research record. No full repository checks, builds, publication or external writes. For C0 only, possible independent controls are X1 on whether a family supplies the assumed fixedness and X2 on the last-operand distinction in §3. No assignments sent.

**Local inputs and outputs.** Worktree $SOURCE, branch codex/tlca25-s26-lx. HEAD and local origin/main 779e9762f19ac47d5ebc4315a6453ad8c396325a. Both formal trees 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Only the following two files are uncommitted in the worktree.

- notes/s26/lx/2026-12-26-escape.md contains the full construction and ordinary proofs. SHA-256 6b64c642c2ee74bb0d211776294507ca5ca59c8f3a639cd9df0c1b14141d21b7
- notes/s26/lx/2026-12-26-evidence.md contains the identical Lean source and run history. SHA-256 f88863689668e499694a23d7b8953e20cd8bf16d2a3f07914607d37d5d00d989

Private outputs beside this report, checkpoint.md SHA-256 11b761ffe762e297436cce48e4c0c137ef53583984a509fa856ee06664a79763 and private-test.lean SHA-256 c0427602e7031fa0ad9e950ef574d1da8d9675e105b0bebc021edf317fc464f7. Source formal/FrontierResearch/Canonical.lean SHA-256 98f9214b6ed21b73fb76e2d73bdd914caa8491da34d93be0d1619ed295d0d23b and Links.lean df076ca5980aadf23f663a47ff30456dab5af50b700e1eaf286e8772228741cb. The formal tree pins all other sources.

Commands used for verification include

    git rev-parse HEAD
    git branch --show-current
    git rev-parse HEAD:formal
    git rev-parse origin/main
    git -C $REPO rev-parse HEAD:formal
    git -C $REPO status --porcelain -- formal
    d=swarm/LX
    python3.12 "$d/../lean-slot.py" < "$d/private-test.lean"
    shasum -a 256 notes/s26/lx/*.md "$d/private-test.lean" "$d/checkpoint.md"
    git status --short --untracked-files=all

Python 3.12.5. Helper SHA-256 0b8af34af0d6f628b9e536da68be2e3b214df8a08f2389e8649a0f950058ae52 checked a clean matching formal tree, then LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in the shared formal directory (toolchain v4.33.1). PASS, exit 0. Local Python byte comparison of the evidence fence to private-test.lean, SHA check, no sorry and relative link validation passed.

**Release.** Release notes/s26/lx/ and private LX/ to C0 for readback and disposition. No retained paths or jobs. Local only, no commits, not on main. C0 handles any public handoff.
