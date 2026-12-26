# Contributing research

This guide is for a new contributor joining a frontier problem. Read
`AGENTS.md` for the full operating rules.

## Choose and claim work

1. Read [the problem](research/problem.md), [the board](STATE.md), and the relevant records.
2. Find an open obligation or a useful next step in an existing approach.
3. Check [coordination](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140)
   and search the issue and approach history before repeating an idea.
   Read the latest comments and reuse the issue for the same target.
4. Post a scoped issue claim before non-trivial work:

```text
Actor/session and role:
Related approach, claim, experiment, or conjecture:
Status: ACTIVE / READY_FOR_INTEGRATION / BLOCKED / SUPERSEDED / ARCHIVE / INTEGRATED
Base commit; branch/worktree; pushed HEAD:
Exact question and deliverable:
Owned write paths:
Read-only or excluded paths:
Dependencies and limits:
Validation plan:
Local-only work: unpushed / staged / unstaged / untracked / not inspected
```

5. Use the record registry for current status and ownership. An issue refines a
   task; it does not replace the registry.

## Record an attempt

Use `templates/attempt.md` for every meaningful investigation, including a
failure or an inconclusive result. Include the exact statement, assumptions,
commands or proof, result, evidence, and what the result does not establish.

```sh
python3 scripts/research.py new A "Short route name"
python3 scripts/research.py lookup A001
python3 scripts/research.py build
```

Use `templates/proof-outline.md` before substantial supporting implementation
or formalization. A cheap falsification test can begin before the outline is
complete.

## Compare overlapping results

When two investigations meet, include a short comparison in the next handoff
on the question's issue. Keep local-only material private. Link the public
revision and name the first step where the assumptions matter.

- [Finite constructions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).
  Which operator, enumeration and rejection rule were fixed before the
  comparison? One admissible merger refutes separation across all schedules.
  To test a particular construction, replay the witness on that precise
  installation. Check separation and coverage for the same operator.
- [Infinitude](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
  For a copying argument, trace the binder and both uses through the actual
  reduction. Try the [covered example](notes/resolution/rounds-test.md).
  If the test also fires there, identify what the uncovered case adds.

For example, “Under the height hypotheses, the
[default certificate](notes/resolution/minimum-test.md) can have a costly
key, but its height rules it out as a minimizer. The next test
needs a witness that satisfies both conditions in one installation.”

Give the next reader one check that could overturn the conclusion. For a
Lean check, name the declaration and any premise still justified by hand.
Update the coordination issue when the comparison changes the shared plan.

## Verify and hand off

Run the smallest relevant checks, then the full base check when practical:

```sh
python3 scripts/check.py
git diff --check
```

For a reproducibility handoff, include the exact commit, changed paths,
commands, results, source hashes, remaining obligations, and released or
retained file claims. `READY_FOR_INTEGRATION` means a pushed, commit-pinned
contribution with this evidence. It does not mean an agent stopped working.

The integrator rechecks the current combined tree, updates affected ledgers and
indexes, and records the final main commit. Do not promote a claim because an
issue closed or a test passed.
