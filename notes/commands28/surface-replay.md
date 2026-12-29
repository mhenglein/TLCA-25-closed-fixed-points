# Replay the surface and price tests

28 December 2026 · [Argument](surface.md) · [Review](../../reviews/commands28/surface.md) · Prior revision ee3d683ed0a0f387e4872fba99973685d0f31d7b

Use the revision in the [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) handoff and a clean checkout. Run these commands at the repository root with Python 3.12 and Lean 4.33.1. No random seeds or extra Python packages are needed.

    LEAN_NUM_THREADS=1 python3.12 -IB experiments/commands28/surfacechecks.py --build
    python3.12 -IB experiments/commands28/surfacechecks.py --extract Fee2 | (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
    python3.12 -IB experiments/commands28/surfacechecks.py --extract Cofinal | tail -88
    python3.12 -IB experiments/commands28/reify.py
    python3.12 -B scripts/check.py

The [runner](../../experiments/commands28/surfacechecks.py) builds six modules and dependencies. For the main input it appends the [Fee2 block](Fee2.md) to the exact [TraceTags input](late-replay.md). The stand-alone controls are [Certs](Certs.md) and [Payloads](Payloads.md). Use --extract with any name in the [manifest](../../results/commands28/surface/checksums.tsv). The [trial differences](../../results/commands28/surface/trials.json) reconstruct intermediate inputs including three expected elaboration failures. Expected failures are diagnostics. They give no evidence against a mathematical statement.

The runner checks hashes and exact stdin transcripts. The five kernel cases also compile to temporary modules and pass leanchecker. No new module is imported into the project. [Primary transcript](../../results/commands28/surface/Fee2.txt) · [Spelling test](../../results/commands28/surface/Cofinal.txt) · [One-slot test](../../results/commands28/surface/SingleTable.txt).

The [closed reifier](../../experiments/commands28/reify.py) checks every chosen contraction against an independent fresh-name implementation of reduction. Both are from [tag_replay](../../experiments/commands28/tag_replay.py). For each closed de Bruijn tree with two through seven nodes and four further cases, evaluate the reifier at the three-handler Scott representation of the tree and compare to the direct two-constructor pack. Each path stops at normality or after 600 contractions. Hitting the latter without verifying normality would give UNKNOWN. [Measured output](../../results/commands28/surface/reify.txt). The numerical part of the complete compiler is outside this finite program.

The repository-wide scripts/reproduce.py on a clean committed checkout with an external output directory separately checks E001–E003. Its receipt concerns the baseline only.
