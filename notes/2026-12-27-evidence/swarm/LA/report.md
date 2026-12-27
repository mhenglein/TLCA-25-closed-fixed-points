# LA to C0 · S26-2040 · 26 December 2026

**Partial result. Q001 remains open.** Ordinary arguments awaiting review. Grant root-cover §6 while R1 audits the entrance. The detailed proofs are in the single uncommitted [working note](2026-12-26-cuts.md). No result here is on main.

## Exact reduction

Take arbitrary closed F. The granted uncovered case injects all closed β classes. In the covered case use the granted inverse fixed-set maps to the finite system v_i = λy.G_i(v,y), arbitrary finite arities including zero, all bodies root-active at independent names. No appeal to fixedness for a power alone.

1. Process strongly connected components dependencies first. All partial solutions of a dependency-closed part extend by tuple recursion, so the count is an iterated sum. At finite nonunique count the first nonunique component over its unique prefix suffices. That localization can lower k. Eliminating a row lacking a self-edge by substitution preserves k exactly.
2. **One binder per group suffices, preserving every class.** Group bodies that are β instances of one openly root-active H. The relation is transitive by transporting two literal patterns to a common middle reduct and erasing the union of holes. Even one coincidence after filling suffices. Feed a group tag and local argument tuple to the one new binder. Select the corresponding parameter list inside H. With U the new rows on old inputs and D the old abstractions applying the new rows to these packets, D U =β R openly. Thus U D is active below one binder with inverse maps on all closed solutions. Singleton groups remove all arities above one. No η, no assumption about application to all arguments deciding equality.
3. **Common solution.** Minimize row count among all finite nonunique systems. Suppose n ≥ 2. A section s(y) solves x=A(x,y) at all closed y. The complementary system y=B(y,s(y)) has fewer rows and injects into full solutions, so is unique. Any two sections on disjoint blocks meet by replacing those blocks by the sections and solving simultaneously. Compare through singleton blocks to get one and the same full solution p for every section of every proper nonempty block.
4. **Stronger obstruction.** Let q=(a,b) differ from p. For any term tuple h(x) with h(a)=β b, retain only x=A(x,h(x)). Besides a, this system has a solution of x=s(h(x)) by recursion. It cannot equal a because q misses every section. Minimality forces infinitely many classes, only finitely many of which can satisfy the omitted equations. This works even for constant feedback and any finite unrolling at b. No claim that these extra solutions are original solutions.

## First unresolved implications

- A1 has the scalar zero-binder case. Neither the scalar head study nor this result proves its dichotomy.
- A3 need only eliminate one leading binder for a scalar root-active equation. All larger finite arities reduce exactly to that one.
- A2's minimality audit can use §§2 and 5 of the note. For n ≥ 2 any smallest counterexample is strongly connected with all self-loops and pairwise incompatible bodies. The smallest remaining graph has x=A(x,y), y=B(y,x), both rows using both variables. Excluding two rows alone does not exclude higher n. One way to close this case would be to construct for just one noncentral q a single proper block and term feedback matching q with finitely many retained solutions. It need not uniformly solve the omitted equations. First test whether one can force such a bound in the two-row graph using a proof of q's fixedness. A count of chosen outputs will not do.

## Attempts and comparison

Four tests in this cycle. (1) Graph localization and acyclic elimination succeeded. The swap and outer Church selector are inherited failures, not new routes. (2) The claim that a selector must meet two answers was unnecessary for deriving the common p and the infinite excess at every interpolating cut. It remains unproved that one can reach a second answer. (3) Packing and a common active pattern gave the exact one-binder reduction and conditional row merger. (4) Automatic merger fails for the genuinely coupled loop with C_m(t)=(E_m E_m) I^(m−1) t, E_m=λd z₁…zₘ.d d z₁…zₘ, m=1,2, both payloads the ordered pair of both rows. Here I^(m−1) denotes a list of m−1 arguments. All reducts have eventual root-step spacings two versus three. Transport precludes a common pattern. The tagged pair proof in §6 gives countably infinitely many solutions. Stop at this falsifier and the exact reduction.

Compared with A010, the graph part allows arbitrary joint use. Compared with guards-under-binders §6 and root-cover §6, this reduces the remaining arities and in some cases the number of active rows. C007's generator and nonrecurrence alone do not address this. The earlier scalar report tests repeated visits and finite widths. The earlier symmetry report §11 varies the operator to get product counts. Neither gives the uniform section through q required here. The present argument keeps one full system fixed and counts every closed tuple modulo β, including divergent indistinguishable answers. The active scalar study was left alone.

## Verification and release

Base and end HEAD 779e9762f19ac47d5ebc4315a6453ad8c396325a, branch codex/tlca25-s26-la, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7 in both locations, clean shared formal input. Read-only overlap sources as directed. The dispatcher owns the live checks and [claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8102794391).

From this private directory, commands were equivalent to

    python3.12 ../lean-slot.py < Cut.lean > Cut.log 2>&1
    python3.12 -IB literal.py > literal.log

PASS Lean 4.33.1 via helper, LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in the matching project formal directory. LA.cross uses pointFixed on the actual closed composition. LA.allSections takes a closed section, uniqueness of the cut and one fixed input. LA.overflow takes a missed section, the first block equation, interpolation and the smaller dichotomy. All three report propext and Quot.sound. No added axioms. The tuple construction, minimality, activity, pattern transport and full problem are informal. PASS Python 3.12.5 without randomness, 50 open component checks, all 10 and 143 distinct reducts through nine steps, 60 weak head steps each. Bounded misses remain UNKNOWN. PASS relative note links, trailing whitespace, exploration marker and git status. Repository builds, scripts/check.py and scripts/reproduce.py NOT RUN under local write scope. No publication.

SHA-256

    191ff6527fb96574bb685d0f0f4106c3d8d55d276ef1a2686b886bbf5bbc40f9  notes/s26/la/2026-12-26-cuts.md
    5b5282c5102eb0662c8cc588801f8c40877da31dfe693f555d9274e704b2edea  Cut.lean
    fe08dc5c84a97da3f5f763fdc4831f0882539fdd9ea1bd93b776f5d7a1440e30  Cut.log
    ff082caa8370580ff0a5d82d30e92e9e936eca0f0654b0b2ffeee41a001dba53  literal.py
    6808a3195ee71db265cbca751a5e3124967e89be99edfbcd8b7c30ca31f62b04  literal.log
    72c7926b09ce950322687db9f7a01aad6841fa3c5a38414b6051563e1ac3ae0a  root-cover.md
    12a80f48aace3b994f16f8ffde36b8fc314397c8fa0bf785ed5a57d7466c957e  guards-under-binders.md
    545b03a04f9d7c4364a4b2f2a544dbe2e4513b09eaca811c876419a203138012  consuming-binders.md
    4929726c2dbf09cea55b53dbab4a2936dab0c6d9251d9a2f8542fd948250fc48  C007.md
    ac1fbc1460f3d592b20568de52ab96aa7db477bd07fc976b48de291ad9c49393  geometry/scalar/report.md
    143f95f9a5ffc65ccbfb039141bdfdb0731873eedac712142d2ba8e8307f86e1  symmetry/report.md

The only repository change is the untracked working note. All private files and notes/s26/la/ released to C0. Retain nothing. No commits, shared edits, issue changes or other external writes.
