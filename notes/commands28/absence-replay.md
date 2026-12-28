# Replay a single missing tag

28 December 2026 · [Argument](absence.md) · [Review](../../reviews/commands28/absence.md) · Prior revision 32cb23e84054413a2b015045cc8af407af5f74ff

Check out the revision identified by the [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) handoff. Run from the repository root with Lean 4.33.1 and Python 3.12. Inputs are deterministic with no external packages or seeds.

    LEAN_NUM_THREADS=1 python3.12 -IB experiments/commands28/absencechecks.py --build
    python3.12 -IB experiments/commands28/absencechecks.py --extract GrantEdge | (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
    python3.12 -IB experiments/commands28/tagmotion.py
    python3.12 -B scripts/check.py

The [runner](../../experiments/commands28/absencechecks.py) builds the five imports and dependencies. It prepends imports of LiteralCoverage.Diagonal and ZeroReturn.Sequence to the earlier Positive1 input from [Ladder](ladder-replay.md). Then it appends the [GrantEdge block](GrantEdge.md). Trap28 adapts the costed projection for a condition on two terms under one substitution, and reuses the direct decoder of Meter28. The old one-operand metric is sufficient to check that decoder path. It is not the final eligibility condition.

[Hashes and trial status](../../results/commands28/absence/checksums.tsv) · [Patches](../../results/commands28/absence/trials.json) · [Final readback](../../results/commands28/absence/GrantEdge.txt) · [Finite output](../../results/commands28/absence/tagmotion.txt).

Use --extract with any manifest name. The runner checks all 19 Lean inputs and transcripts including five expected nonzero diagnostic runs. Fourteen successful runs are checked for errors and recovery axioms. GrantEdge, OtherRead and the three smaller independent controls are compiled in temporary directories, then rechecked with leanchecker. MoreRoom is the same proof through Call.off with the last corollaries omitted. OtherRead appends a different corollary to that prefix. MissingTag adds the finite necessities to MoreRoom. GrantEdge also verifies the exact eligibility obstruction and the all-spellings conclusion for the whole embedding. No permanent Lean modules are added.

The [finite control](../../experiments/commands28/tagmotion.py) explores each of nine closed tags for three ordinary single-redex steps including under binders. It checks all distinct ordered pairs of descendants with a common starting tag, allowing equality, on three small control operators. The root output must copy the actual right child twice. The selected decoder path is restricted to operands beginning with two lambdas and has a cap of 160 contractions. Both de Bruijn and fresh-name implementations from [tag_replay](../../experiments/commands28/tag_replay.py) check every tested single-step child set. A stopped test would be UNKNOWN. The result on arbitrary tags and β-classes comes from the proof.

Run scripts/reproduce.py on a clean committed checkout with an external output directory for the separate E001–E003 baseline. It does not check the new theorem.
