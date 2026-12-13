# Current state

[Q001](research/questions/Q001.md) remains open. The verified sizes are 1 and ℵ₀. We have no finite example above one and no proof that such an example is impossible.

* [C001](research/claims/C001.md) gives the endpoint results. Two source readings and a fresh replay covered the proof at 08c1079.
* [C002](research/claims/C002.md) gives an infinite family when the head variable is the first argument. The Lean proof at e61e0b8 passed 74 audits across both modules and kernel replay.
* [A002](research/approaches/A002.md) records a gap. Independent replacements in a common reduct need not yield independent head computations.

## Remaining scope

By the [published results](sources/README.md) and C002, a finite counterexample with at least two classes must reduce to an abstraction, have no normalizable fixed point or recurrent zero fixed point, and have no head normal form headed by the first argument. Its closed parameterized Turing family must collapse. A later head variable is still possible, as is a body with no head normal form.

Next investigate which fixed equations can be encoded under a later head variable. A proof that assumes the arguments are harmless would miss this case.

[Issue 4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/4) · Codex TLCA25 · base ec42a11 · [history and integration checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/actions). No priority claims.

The [two reviews](reviews/C002.md) led to a four-page proof with explicit freshness conditions. The formal and infrastructure checks passed on fresh sources at 631a105. Subsequent changes cover only the paper and records. The handoff releases the issue 4 paths. No active writer on Q001.
