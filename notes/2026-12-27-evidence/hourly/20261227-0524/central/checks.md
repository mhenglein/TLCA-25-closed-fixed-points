# How to check H27-0524

Input versions in [version.log](../../../../../results/dec27/hourly/20261227-0524/central/observations.md#out-29). Clean formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Main 2d6fe3160a8816a06a16f183d0a870122a509a89. Fixed v2 digest 7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c. All files here are private scratch, independent of the approval list. Run these in this central directory on this machine.

    bash full.sh
    shasum -a 256 stdin.lean
    cmp stdin.lean certified-cut.lean
    cmp stdin.log certified-cut.log
    for f in tagged controls arity
    do
        python3.12 -IB "$f.py" > "$f.recheck"
        cmp "$f.log" "$f.recheck"
    done

* Lean 4.33.1, one job, warningAsError true, existing clean library, no repository edits. full.sh uses check.sh, the prior round's input and the original private lean-slot.py with lake env lean --stdin. The full input SHA-256 is c9bbca99bc29fa6b46a2c95485b288eea46e401be7bd5609c7bec2695de39699. Repeat PASS, identical output. No admissions, additional axioms, warnings or errors. Axiom readbacks include standard foundation axioms only. [Final validation](../../../../../results/dec27/hourly/20261227-0524/central/observations.md#out-7). Earlier failed proofs, linter diagnostics, and shorter successful checkpoints are retained. The final file names are stdin.lean and stdin.log. The earlier certified.lean lacks the additional last step proving actual binder use in the library term.
* PaidTail checks arithmetic with explicit premises. No proof of the existence of the initial v2 approval, grid, visible marks, causal assignment or descent step for the compiler. Reset.markedOrigin needs the domain and spent facts in shift.md. Reset.identitySupply, Reset.activeSupply require the stated Moving facts. Supply.exposed is the local theorem on finite marked beta scripts with tracked initial labeling and an actual A R^k route. The project Red is reflexive transitive parallel reduction on T Empty, with variable capture avoided by Option binders. Exact direct host and nonvacuous output roles are separate. Needs.twenty assumes the phase obligations, and does not prove any trial exists.
* Python 3.12.5 deterministic direct replays. tagged.py PASS over 0,1,2 intervening vertical blocks with a genuine duplicating continuation and a wrong-sibling negative. controls.py PASS on P I, 1,801,960 bounded suffix/split checks and 325 dummy headers. arity.py PASS on the nine stages and 28,688 periodic offsets, with the postponed nonliteral identity challenge. Initial conjecture of two extra (window,k) possibilities was false. There are eight. The 24 possibilities follow independently by considering the two adjacent blocks and the last previous A. No claim to cover actual approved scripts by finite enumeration. No expanded installation was executed. No random seed.
* No repository changes. Project organizational checks and scripts/reproduce.py NOT RUN. No release, integration, or publication of proof files. Assertions on GitHub are a coordination handoff. These results have not been integrated into main.

After audit, Cut.lean checks Run and Nine.Walk arithmetic for the new cutoff. The earlier certified-expanded checkpoint includes the binder occurrence theorem but predates Cut.lean. The old cutoff lemmas in inherited declarations remain separate. Use the final script and digests above.
