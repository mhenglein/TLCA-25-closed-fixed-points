# Internal row and readback audit

28 December 2026 · [Argument](../../notes/interior28/retract.md) · [Finite lists](../../notes/interior28/returns.md) · [Replay](../../notes/interior28/replay.md)

The two checks below were independent probes before the λ example. The example and the finite-list theorem are subsequent work by the coordinator. This file records the limits of each first verdict and the checks against the actual statements.

## First probe, retaining a phase

Target an invariant retract on one nonrepeating orbit, then all the phases of one projection. The first falsification test assigns arbitrary payloads, including negative times. Shift plus cross-time disjointness already excludes every fixed point. Stability only on the retract range is enough when composing the retract with F. The proof uses the fixed point of ρ ∘ F, then applies ρ again. [Raw](../../notes/interior28/Raw.md) checks those implications. The seven printed dependency lists cover the principal claims. The standard totalizer argument separately rules out effective invariant precomplete subsets of those phases.

The finite-support argument needs care. A finite list of designated leaves in a certificate is compatible with **erasure** of their phases in the result. F need not commute with the enclosing operation. [Small](../../notes/interior28/Small.md) has natural-number phases and a separate fixed value. Its operation sends phase zero to that value and later phases back to phase zero. The shift and operation do not commute. All values have finite list support.

Two corrections to possible stronger readings of the initial test matter.

* A β-invariant natural height increasing by one under F on **all** closed inputs is impossible by the ordinary fixed-point theorem. Even restricting this height to a whole doubly infinite orbit is impossible, since looking backwards would give negative values. The conditional implication `no_fixed_of_strict_support` does not provide a candidate height. On the disjoint raw union the available phase takes integer values.
* Neither a c.e. invariant subset alone nor an abstract totalizer automatically yields a closed retract. The result uses the computable action when applying precompleteness. The fixed point of ρ ∘ F needs no totalizer.

## Second probe, reading back a payload

The proposed cancellation would use Pᵢ(H(Pⱼ x)) = Pᵢ x to infer that H(Pⱼ x) carries the same raw phase or even that it equals x. The tagged domain in [path retracts §1](../../notes/resolution/path-retracts.md#1-statement) is only the chosen representatives and the tagged copy. It need not contain that observed value.

[Shadow](../../notes/interior28/Shadow.md) implements endpoints a,b, independent tags, integer-time raw states and a second set of states indexed by the same codes. Pᵢ reads the code and writes the time. The endpoint-preserving H sends a raw state to its corresponding second state. F shifts raw states and fixes the second states. Pᵢ reads back exactly, yet H(P₀(tag 0)) is fixed and is in no raw phase. The internal predicate is preserved by both operations. Cancellation would need a stronger domain. The test models the displayed fragment for the specified observations, with no claim about all operations on a set, a λ model, a path metric or syntax.

The earlier [ordered-path report](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8146691288) needs a position in the reductions of recursive calls. The [injective replacement](../../research/claims/C010.md) preserves periodic classes and does not by itself give a decoder for values after arbitrary observations. Neither provides the missing cancellation. The probes' open question of whether an actual λ observation could erase the phase is answered positively by [the new construction](../../notes/interior28/retract.md#a-genuine-example-on-the-generated-set).

## Readback of the new construction

Check both directions before using the classifier. Its marker is fixed before F is installed. For each first coordinate z, the second-component fixed point w is taken **without assuming** that ⟨z,k⟩ is fixed. It makes the whole pair fixed, at which time w = k follows. This avoids inferring existence from the kernel alone. The Lean example chooses the classifier existentially and packages the same F,T,k for the five conclusions. The last theorem `onRow` is conditional on range and readback. The ordinary argument instantiates those hypotheses with T and an actual projection. It uses no global injectivity of Pᵢ.

For finite lists the implication in §1 uses a *single* observed image at each return. The finite action in §3 additionally needs simultaneous cross-readback at different entries. A finite cover per point alone does not choose a uniform successor. The extra argument uses c.e. equality and the precomplete domain of closed inputs. It does not imply precompleteness of the observation programs. No result here supplies the missing fixed class under an assumption of finite exhaustion.
