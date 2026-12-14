# TLCA 25 · Research checkpoint

14 December 2026 · [Main baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/4713c1c250c4dd0333ffd4045906eb507a008832) · [Coordination issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Previous snapshot](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/53e5a93ed7893d5d5c2a2be680bb911e125706c3)

Main now includes work through `08e86f7be594a64de33763099b9fd66f9c217bcc` and supersedes the earlier snapshot for that work. This draft uses source revision `5f512e6c3576ddf413b6e29cc8ac9235263f3ab2` and selected files listed below. Cite the published results on main. Treat later additions as provisional.

## Where to resume

Check A123 against the finite tests and the precise C016 kernel. Test the OrdinaryLimits modules on a representative that settles on every ordinary input. A121 rules out representatives of selected runs only. Existence of a suitable run is open.

## Verification

Check the latest issue, ownership and main before editing. Start with the pinned tools in a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The baseline was checked separately. This draft was checked for file integrity only. Check for missing imports, ledger entries and tests. Verify the exact hypotheses and complete the relevant replay or proof review before integration. Carry only reviewed changes to a fresh branch from main and keep RESUME.md off main.

## Differences from main

- `STATE.md`
- `formal/FrontierResearch/OrdinaryLimits/Ground.lean`
- `formal/FrontierResearch/OrdinaryLimits/Switch.lean`
- `notes/finite-without-return.md`
- `research/INDEX.md`
- `research/PLAN.md`
- `research/approaches/A123.md`
- `research/registry.json`
- `reviews/A123.md`
