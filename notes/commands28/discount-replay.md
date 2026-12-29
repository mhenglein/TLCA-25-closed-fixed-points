# Replay the ordinary spectrum and its negative controls

28 December 2026 · [Argument](discount.md) · [Review](../../reviews/commands28/discount.md) · Branch base 2c8f2bd371e42157e0608ddc0d4a40a144200fcc

Use the revision in the [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) handoff and a clean checkout. Lean 4.33.1, Python 3.12. All inputs are deterministic. No seeds, network queries or nonstandard Python packages are needed for the calculations. Run at the repository root with a preinstalled toolchain.

    LEAN_NUM_THREADS=1 python3.12 -IB experiments/commands28/discountchecks.py --build
    python3.12 -IB experiments/commands28/discountchecks.py --extract Tiers | (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
    python3.12 -IB experiments/commands28/discount.py
    python3.12 -B scripts/check.py

The [runner](../../experiments/commands28/discountchecks.py) builds three named dependencies and imports. It constructs Tiers by appending [PricesByTag](PricesByTag.md) to Positive1 from [the previous replay](ladder-replay.md). The separate control [Lifted](Lifted.md) is independent of that input. The [patches](../../results/commands28/discount/trials.json) reconstruct every other trial. The left flag, projection and compilation portions adapt the corresponding sections of [Moving](Moving.md). This is intentional reuse with a narrower eligibility condition for the two-binder case and a new explicit choice of additional operand.

[Manifest of input and transcript hashes](../../results/commands28/discount/checksums.tsv) · [Dependency readback](../../results/commands28/discount/Tiers.txt) · [Control driver](../../experiments/commands28/discount.py) · [Control output](../../results/commands28/discount/discount.txt).

The runner checks all 19 input hashes and outputs. A diagnostic entry needs the expected nonzero exit and exact transcript. It is not proof evidence. Twelve successful entries use strict warnings. Three are also compiled to temporary objects and rechecked with leanchecker, including Tiers and the independent SecondLook. Use --extract with any manifest name to obtain the exact Lean input. The two reviews used the same Tiers transcript, SHA-256 57c80b855d07223ec6ff44f950615d15719d4ad96fe94a65dccdfe6acc81f9df. The reviewer also reran Turning, an earlier input in [the previous manifest](../../results/commands28/ladder/checksums.tsv).

The finite control checks ordinary one-redex child sets using the repaired indices and a fresh-name implementation in [tag_replay](../../experiments/commands28/tag_replay.py). It uses the height range 2–12 inclusive, four indices, three small operators, and up to 160 steps on the displayed operator reduction. The [output](../../results/commands28/discount/discount.txt) includes the old failed timing control. This is separate from the proof for all indices, all prices and all spellings. No finite absence of an equality is used. Run scripts/reproduce.py on a clean committed checkout with an external output path for the project's E001–E003 baseline. This baseline does not replay the spectrum tests.
