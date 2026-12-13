# Testing closed fixed classes at one input

13 December 2026 · [Issue 107](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/107) · [PDF](../output/pdf/oneinput.pdf) · [Standalone LaTeX](../paper/oneinput.tex) · [Proofs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/a2a2e3fb1d99e9d382a2b2e68b205180218aaad8/formal/FrontierResearch)

## Two independent readings

Codex drafted the paper. Separate Codex readers checked it. This is a working paper without external peer review.

1. The paper-first reader read [the question](https://tlca.di.unito.it/opltlca/problem25.pdf) and [the initial draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3b60001378a92d29cdfbd46207bc3c7a4b54ded8/paper/oneinput.tex) without opening prior reviews or Lean. The reader reconstructed why a successful certificate forces its two outputs into the same class, how the marked input in the Ω example forces one exponent, and why different pairs can pass. The reader found three arguments too short. The revision gives the syntax and finite enumeration, recursion and interpretation of the second input, induction on disjoint marks and substitution, and the surviving unused binder in each tagged term. The first reader could access only indexed text for the MPSS proposition. The lead checked the [author PDF](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=14) and its hash separately.
2. The source and Lean reader compared the [clarified lemma](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5822481c0605241c7e78169af957e6cf874ec686/paper/oneinput.tex) with the proof modules and the original question. The quantifiers, Ω terms and application of the λI result match. The reader asked for the bridge from countable syntax to the sequence definition of infinity, and for a distinction between directed reductions in Section 5 and the Lean fixedness statements. Both are now explicit. The logical implication of Theorem 1 needs no preservation condition. The converse of that implication is not asserted.

On [re-reading the expanded proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d473f1b189a88deef332f408d9211b501c26a881/paper/oneinput.tex), the first reader accepted it as a partial result and requested three clarifications. The final version gives the bound k ≥ 1 for the intermediate form on the second path and uses the proper subterms of A to justify the size comparison. For the evaluator the reader suggested E = V V. The correct application is E = P P with P = λp.V(p p), so that E reduces to V E. The article spells out that choice.

[Section 2](../paper/oneinput.tex) cites Barendregt and Terwijn, pp. 2–4, including Theorem 3.3 for a partial search. The Lean proof builds the specific search and uses no general recursion theorem as a premise. See [A073](A073.md), [A072](A072.md) and the [source notes](../sources/README.md#testing-one-input-against-several-outputs). The counterexample concerns a specified pair at Ω. It does not give a finite count above one.

## Standalone check

The [revised source](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e96ec713167a9e7636d89964af6f1b810caf4d3c/paper/oneinput.tex) is self-contained. Build it as the only file in a fresh directory with Tectonic 0.17.0 and standard packages.

```sh
SOURCE_DATE_EPOCH=1797120000 RAYON_NUM_THREADS=1 tectonic -Z deterministic-mode oneinput.tex
```

The clean build and the build from the repository were byte-identical. All four A4 pages were inspected at the final revision. The article uses 11 pt Latin Modern with 3 cm margins. The references, baseline text, displayed equations and page breaks were legible. All 12 printed Lean targets match their named declarations in the public proof revision. All four external references returned the expected documents or publisher page. The [published pair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/0a861c8557f1c6075c0f0f547e539f1536523d5a) has these SHA-256 values.

| File | SHA-256 |
| --- | --- |
| `oneinput.tex` | `c0e3943472a015671426a7f53a68fac5d8f494f7454a7603b4483a66904988ed` |
| `oneinput.pdf` | `266868c8903efcdebc06abf532d10eb52089e2b32e3f2e01135847d813e0acaf` |

[Integration and public main checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/105) apply to the new pair and the unchanged catalogue. The 25 previous article pairs, including [canonical.pdf](../output/pdf/canonical.pdf), are unchanged.
