# TLCA 25 · Research checkpoint

14 December 2026 · [Verified baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/07a8d05d8d09321eab5202bd0114824801ba7bba) · [Coordination issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Previous draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/4c4bbae34a0559e1f5c534c7ce1a73478f8f4318)

Main is at `07a8d05d8d09321eab5202bd0114824801ba7bba`. The research checkout was at `2946a8404d42ca170a157ea2a08b5368b8e710bf` when these files were selected. Use main for citations. Treat any additions below as provisional.

## Where to resume

Start with research/approaches/A118.md. Check the combined clean replay for the six FiniteInterpolation modules and the review of the ordinary extension in issue 138. The individual checks do not supply a closed representative. Test whether every proposed representative must eventually disagree on some ordinary input.

## Verification

Read the issue for current ownership and later checks before resuming. Run the following from a clean checkout with the pinned tools.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The published baseline has its own checks. This snapshot has been checked for file integrity only. New files may lack imports, registration, tests or review. Confirm the relevant results independently and carry only verified changes to a fresh branch from main. Keep this file off main.

## Differences from main

- `STATE.md`
- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/FiniteInterpolation/Count.lean`
- `formal/FrontierResearch/FiniteInterpolation/Main.lean`
- `formal/FrontierResearch/FiniteInterpolation/Reach.lean`
- `formal/FrontierResearch/FiniteInterpolation/Sequence.lean`
- `formal/FrontierResearch/FiniteInterpolation/Thin.lean`
- `formal/FrontierResearch/FiniteInterpolation/Trial.lean`
- `formal/audit.json`
- `notes/finite-interpolation.md`
- `research/INDEX.md`
- `research/PLAN.md`
- `research/approaches/A118.md`
- `research/registry.json`
- `reviews/A118.md`
