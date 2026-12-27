# Where the two constructions differ

27 December 2026 · [S26-2040 handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8131266246) · [R27 claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8130906165)

The question after [#195](https://github.com/mhenglein/TLCA-25-closed-fixed-points/pull/195) was whether membership in D = {(Y P,Y Q)} could be required just at fixed points. Two parallel investigations addressed different meanings of the state.

## Literal solutions

In the [released S26-2040 argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8131266246) the two desired Church pairs themselves must be fixed by the new operator. Its reported conclusion is stronger than an infinite count. There are fixed pairs parametrized by closed terms, with injection in each coordinate, such that even mixing the first coordinate of one with the second coordinate of another cannot give a pair in D. No assertion of fixedness for those mixtures is required.

The reported proof traces the two substitutions through the same coordinate output. The old pack and the guarded print comparison force a surviving input. The recursive implementation redirects these uses through separately tagged calls. A hypothetical single reader at both indices would have to remain productive after peeling off every forced head, whereas the tag comparison excludes a productive representation. The independent assessments were conditional on the prior stage and list arguments. The separate assertion about exact depth at other indices did not receive those two verdicts. This note records the public conclusion and assumptions. The private S26-2040 proofs and experiments belong to [that separate scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8130899944). They were not inputs to the R27 proofs.

## Stored readers

For [R27](construction.md) the two desired pairs occur as observations. The stored terms are the programs themselves. Thus the literal-pair theorem does not rule out the observed count. In the other direction, a deterministic update H using only observations could not both fix the two desired pairs and require D on every fixed term, assuming the preceding result. In particular a candidate implementing the swap on the four visible combinations and excluding all other fixed terms cannot work. This conclusion needs only the law on those four combinations. The separate [odd-step obstruction](Returns.md) addresses an exact implementation on **every** input, where even an abstract function fails.

## Packed readers

In the [code test](codes.md) a state is neither a visible pair nor a pair of executable programs. It is the image of one program under a particular list classifier. The obstruction uses the occurrence of a protected pack at a common extended reduct. It requires no projection supplying either original answer. Its endpoint proof depends on the specific placement of the decoder under the pack. Another classifier with the very same β-equivalence on inputs need not meet that hypothesis.
