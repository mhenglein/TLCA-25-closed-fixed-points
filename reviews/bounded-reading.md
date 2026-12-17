# Review of bounded reading

17 December 2026 · [Proof](../notes/bounded-reading.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7818637569) · codex/tlca-25-20261214 from 5e1d82a99cccc57a571ef7e2dec5c6a1b537b55d. Clean reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Checks and revisions

* In §§1–3 independent checks examined the serial charge, including reductions under a binder and the case where the prescribed decoder expression never appears. The application to normal I has to stay pending until an actual binder exists. On successful programs transport the prefix only, with the same number of rounds, and use the triangle for the remaining work. On a stalled program even a binder reached by a different reduction order would contradict head divergence.
* Check the uses of fixedness after allowing stalls. A stalled print need only become S after one application of F. The proof now works with up to eleven applications for the payloads along a display. The conditional count needs coverage, and the old condition on the other slots of a negative walk need not be possible. No identification of the stalled print with S is used.
* Independent adversarial review of §4 considered the obstruction at an open stage in [the earlier root test](../notes/nested-cuts.md#2-the-root-test). A hole here has no weak head form even with its local variables free. A component which simply stops at a local head cannot be treated as such a hole. Track internal reductions in holes with separate marks. A marked generation can be hidden inside such a hole, so internal normality outside the holes alone does not give the contradiction. The comparison to the blocked call and the intervening field names is essential.
* In §§5–6 independent review checked partial computations, the square estimate and the finite self-query. It supplied the stronger necessary condition for a repeated activation. The introduction now specifies the bound for accepted queries. Completeness at arbitrary depths outside (5) is unproved. Also the time of the final preparation need not be included in the external step count. All of these arguments leave the possibility of a finite first threshold.

## Reproduction

Use Python 3.12 and a single Lean thread in the pinned environment.

```sh
python3.12 experiments/bounded-reading/trace.py | diff - results/bounded-reading/check.json
cd formal
python3.12 ../experiments/bounded-reading/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/bounded-reading/trace.py) cb3b911b6af816abf2b27144c0341294d19ffced6416dac6dc00a4d8c292b2bf
* [Named syntax and substitution](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Results](../results/bounded-reading/check.json) 1c5506c486d627d0347bba12d25f7adeb6463698dc251536312f5974dd9b5176

Python 3.12.4 PASS. At delays h=0,1,2,5,12 the experiment enumerates all parallel developments through h+7 rounds on a small term releasing a growing call. The final application can fire first at h+2. A separate test by head steps compares the 105 endpoint and round combinations against the independently generated literal unfoldings of the call. One path bypasses the complete prepared expression. The initial attempt at this last test still used I A at delay zero, so that case now uses the full simultaneous contraction. The arithmetic test explores 64,030 states up to depth 12, initial prices zero to five, further prices zero to four and extra charges zero to two. It checks the square bound even allowing smaller padding than required. These are controls for the price and the induction. No search for an unrestricted fixed point count is implemented by the driver.

Lean 4.33.1 stdin PASS. Can one subtract the length of the prescribed delay even on a path already consuming the final argument? Guard.consume uses actual parallel rounds and normal syntax from Directed.Delay. Guard.credit takes a forward preparation, normal code, a decoding path, a prefix on the operator reaching a binder, and a suffix from its application. It produces a directed comparison to the suffix endpoint with the delay subtracted. Both theorems report propext and Quot.sound. They do not establish program installation, the root tests, the totality argument or separation.
