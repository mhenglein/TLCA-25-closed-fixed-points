# Earlier investigations of the same count

24 December 2026. **[TLCA 25](../../../research/problem.md) is open.**
The following two histories are working notes, with their original dates
and terminology. The [current board](../../../STATE.md) and
[registry](../../../research/INDEX.md) distinguish current work and
reviewed claims. Inclusion here changes no registry status.

## Captured arguments

[4d8dfb7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/4d8dfb7a09ed3217d6fbc879752a9e76ae6bd5e8)
contains 42 commits beyond the common base. Start with the
[proof](../../captured-arguments.md) and its [scope review](../../../reviews/captured-arguments.md).
The 35 reviews named after notes on this branch refer to those notes.
They are outside the numbered claim ledger. In particular the
[isolated sequence review](../../../reviews/isolated-arguments.md) records
the [withdrawal of arbitrary restorations under a binder](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7844375809).
That step must not be used.

A useful example of the quantifiers is the
[A108 test](../../astra-dec21/a108.md). It starts with one particular
menu and two specified fixed classes, p and q(t). In that situation the
probes give infinitely many fixed classes of F. We do not know how to
reach this situation from any two distinct fixed classes. The
[direct Lean input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7933339762)
and [finite list extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7934555958)
document the hypotheses. See also the separate
[reader](../../astra-dec21/reader.md),
[history](../../astra-dec21/histories.md) and
[Ω](../../astra-dec21/omega.md) tests.

### Six stopped arguments

The [earlier board](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4d8dfb7a09ed3217d6fbc879752a9e76ae6bd5e8/STATE.md#L26-L31)
listed six diagnostics. Only the first gives a counterexample to its
stated shortcut. The other five identify missing inferences.

1. [Two axes](../../astra-dec21/stopped.md#1-two-open-axes-without-leastness)
   at a fixed base can leave a visible variable in every iterate. The
   example lacks the least-tree condition.
2. [Waiting for a certificate](../../astra-dec21/stopped.md#2-a-default-for-an-undecided-event)
   leaves fixedness unproved if the wait never ends.
3. [Matching positions](../../astra-dec21/stopped.md#3-position-matching-for-the-scheme-printer)
   needs a reason why [condition (755)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/universal-dec20.md#L13722)
   should hold when backs repeat and targets occur among the prints.
4. [Paying for one side of a meeting](../../astra-dec21/stopped.md#4-paying-for-only-one-side-of-a-meeting)
   leaves the other duration in the required upper bound.
5. [Testing literal decoder spellings](../../astra-dec21/stopped.md#5-spelling-models-and-common-reducts)
   misses common reducts. The bounded model search is **UNKNOWN**.
6. [Eliminating a shared print](../../astra-dec21/stopped.md#6-eliminating-a-shared-print)
   by confluence alone gives no strict size or duration descent.

## Route C

[cffe6ca](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/cffe6ca96c3d879bd5d32cef2bb4ba28507f107a)
contains 153 commits beyond the common base. Read the
[independent approach](../../route-c.md) alongside the earlier records.

- Its head-variable proof covers [C002](../../../research/claims/C002.md).
  The [tagged collision argument](../../route-c.md#a-necessary-condition-for-any-finite-count)
  overlaps the methods of [C004](../../../research/claims/C004.md)
  and [C005](../../../research/claims/C005.md).
- Compare the [menu](../../route-c-menu.md) and
  [hidden arguments](../../route-c-hidden-trace.md) with the transformations
  of [C010](../../../research/claims/C010.md),
  [C011](../../../research/claims/C011.md) and
  [C018](../../../research/claims/C018.md). Check which periods and
  which classes each transformation preserves before composing them.
- [C006](../../../research/claims/C006.md) guarantees the eventual
  appearance of a requested closed term. The proposed
  [persistent occurrence bound](../../route-c.md#what-any-finite-counterexample-must-contain)
  asks that *every further reduct* retain a chosen multiplicity of a
  normal pattern, with at most one exceptional class. It is an ordinary
  argument in the draft. The integration review did not certify that proof.
  The [stress test](../../route-c.md#stress-test-for-the-restriction)
  also explains why the restriction by itself would be insufficient.

The A123 [presentations](../../astra-dec21/presentations.md) and
[continuations](../../astra-dec21/continuations.md) belong to a stopped
approach. A fixed *finite* menu can be avoided under the stated
hypotheses. The [original handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930959501)
reports reviews of the finite and uniform arguments. It supplies no
separate review files for those full arguments. The
[Ω tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930093486),
[numerical checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930920235)
and [strict projection check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7931431624)
cover individual steps. The [scope limit](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7931578315)
is essential. Coverage by arbitrary presentations remains a separate question.

## What was rerun

The integration retained the 187 and 239 added files byte for byte.
The six board entries above were reconciled separately. Commit-pinned
GitHub links were checked against Git objects and published history.
All 210 and 124 distinct issue comment identifiers per branch occurred
in the 23 December snapshot. A comment can document a computation
without supplying an independent mathematical review.

The [registered checks](checks.md#reproduction-on-a-clean-committed-checkout)
only exercise three diagnostics. The following **additional checks**
used Python 3.12.5 and Lean 4.33.1. The revision
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6` in the first audit
identifies the Lean compiler. The imported modules were unchanged at
[ab4f0c0](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/ab4f0c05c033f4615c898497cd413a05b0d09c26).

| Sources | Scope of replay | Result |
| --- | --- | --- |
| [Captured examples](../../../experiments/captured-arguments/) | 36 saved JSON files, plus decoder-sites and reader-origins under [Astra](../../../experiments/astra-dec21/) | All 38 exited successfully. All 36 stored outputs matched byte for byte. |
| Captured Lean generators | 35 files ending in `_lean.py` and `lean_check.py` | All 36 inputs passed. |
| [Route C](../../../experiments/route-c/) and Astra blocks | 121 programs at defaults plus an extra probe on identity and Ω. Two imported helpers. | 122 successful executions. Search limits still apply. |
| Historical Lean inputs | 16 from the first history, 10 from the second. These include the A108 and A123 tests linked above. | All 26 passed without warnings. |

For the first history run each named generator with `python3.12 -B`
and pipe its output to `lake env lean --stdin` from `formal/`.
For the other Lean inputs follow the assembly instructions in the cited
notes and comments, compare the SHA-256 digests where supplied, and use
`lake env lean -j1 --stdin`. For the Python examples use
`python3.12 -B` from the repository root, adding `-I` for
`decoder-sites.py`. The extra call was
`python3.12 -B experiments/route-c/probe.py 'λx.x' '(λx.x x)(λx.x x)'`.
Per-process limits were 140 seconds for captured examples, 240 seconds
for Route C and 420 seconds for the batch Lean runs. Bounded failure
to find a witness remains **UNKNOWN**. No exploratory Lean source was
added to the formal library.
