# Replay the finite prefix test and the painted singleton

28 December 2026 · [Argument](late.md) · [Review](../../reviews/commands28/late.md) · Prior revision 6b26b131d9a5691b5e32f4a1de611b71e79f39bc

Use the revision in the [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) handoff and a clean checkout. The commands at the repository root use Python 3.12 and Lean 4.33.1. No random seeds or extra Python packages are needed.

    LEAN_NUM_THREADS=1 python3.12 -IB experiments/commands28/latechecks.py --build
    python3.12 -IB experiments/commands28/latechecks.py --extract TraceTags | (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
    python3.12 -IB experiments/commands28/addressed.py
    python3.12 -B scripts/check.py

The [runner](../../experiments/commands28/latechecks.py) builds six specified modules and dependencies. For the main input it appends the [TraceTags block](TraceTags.md) to the exact [GrantEdge input](absence-replay.md). The stand-alone controls are [WalkOnly](WalkOnly.md) and [EtaCommon](EtaCommon.md). Use --extract with any name in the [manifest](../../results/commands28/late/checksums.tsv). The [trial differences](../../results/commands28/late/trials.json) reconstruct intermediate inputs including the seven expected elaboration failures. Expected failures are diagnostics. They are never used as evidence against a mathematical statement.

The runner checks source and output hashes and exact stdin transcripts. The five kernel cases also compile to temporary modules and pass leanchecker. No new module is imported into the project. [Primary transcript](../../results/commands28/late/TraceTags.txt) · [Diagram review](../../results/commands28/late/UPath.txt) · [Ancestor review](../../results/commands28/late/RawUniversal.txt).

The [finite control](../../experiments/commands28/addressed.py) checks each selected single contraction against all possible children in both the fresh-name and de Bruijn implementations of [tag_replay](../../experiments/commands28/tag_replay.py). Use two small operators, three closed tags, the normal, reducible and marked output stubs, level zero and the next five levels. The cap per path is 200 contractions. Running out of steps would give UNKNOWN. Three withdrawn orders overshoot the restored redex. The successful schedule first prepares the index and preserves the restored root while finishing its operand. [Exact output](../../results/commands28/late/addressed.txt). These small stubs never execute the full numerical worker.

The repository-wide scripts/reproduce.py on a clean committed checkout with an external output directory separately checks E001–E003. Its receipt concerns the baseline only.
