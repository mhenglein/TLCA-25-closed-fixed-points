# Which copy supplies the first field?

29 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8178395745) · [Local proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8178566824) · [Result](split.md) · [Limits](split-limits.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `c7e203bf798e168ca6b449758c9c92b3991c7f7c`, draft #196. Parent writes only additional files under the four moves28 directories. Preserve the formal library, problem, ledgers and publication freeze.

The [varying-program proof](reverse.md) assumes two extra tests at non-packet inputs. Return to the [actual equations](relay.md). The [adjacent investigation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8178452366) asks for two equalities at the axes of a term. Here we start with a diagonal equality and a packet specialization and ask what remains in the open reduct.

1. Split a free variable into two before reducing. Check whether a reduction through identification of the names lifts to the split term. Try a variable originating in the first component as a falsifier.
2. Change only the first signal of a packet in that equation. Any claimed preservation must justify why the first argument K in a particular reduct remains K.
3. If the second component supplies the head, specialize the first component and cancel only after excluding a lambda at the projection. Seek an actual open reduction of the projection.
4. Identify which part of the list comparison still needs information about the two split names. Preserve a counterexample to going straight from one projection to the whole packet.

Stop at proof, counterexample or five to eight unresolved versions. Keep the failed inputs, diagnostic logs, both reviews and the limits of the result.
