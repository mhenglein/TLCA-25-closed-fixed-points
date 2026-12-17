# Review of the pending arguments at a first query

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7803618066) · [Argument](../notes/query-schedules.md) · base `cbe25ee3971f4048819868b6ac0b7fd95faa8fd1`

## Adversarial checks

* The two projected traces can be different lengths. Only the earliest selected event is needed. All earlier displays match. For the other selected events trace back the whole call to the instant just before that earliest one. At that time the state has just the two active halves and the exterior arguments. There is no decoder operand in which another live call could be stored.
* Independent checks of the projection identified a transcription error for different halves. The operator after a mixed pair starts with **the second half** applied to P. Corrected in §1. The new recursive pair likewise takes both halves from the second. The only overlap of the last binder with release, the reduction inside λv.R v, is why R must have guarded syntax even for a divergent F. The projection uses the inherited ranks on component paths. A fresh comparison starting with rank zero would give no protection to the terminal marked calls.
* An early version only treated normal labels. The ordinary proof permits reductions in any label and excludes nesting of the required live ancestors by tracing their subsequent use in the same segment. The translated labels can be open. The proof only recovers their old classes after filling z. Freezing one occurrence by a fresh name before translation gives the same head computation up to first demand. This checks actual use even when substitution later gives divergence. Two independent reviews checked the argument for normalizing arguments and the extension to unfinished segments. One can use a separate finite path for each label.
* A controller that supplied the selector **before** the trials would have an extra operand. Putting it in the continuation leaves just the counter plus exterior operands, even with nonstandard consumers. Independent checks covered the last successful entry and all ranks. Large incoming ranks can propagate to the selector and the root of a field. They cannot enter the interior of a closed field passed whole. Decoding must give a reduction **to** the literal trial. Mere convertibility would not give the upper ranks used here.
* The control carrying an entire enumeration in an ignored operand defeats the simultaneous occurrence test. Its only event inside the single argument on the chosen paths has a vacuous binder. Therefore the activation test still applies. The argument does not establish a universal restriction on the number of distinct binders that can actually be executed.

## Reproduce

From the repository root run

```sh
python3.12 experiments/query-schedules/trace.py | diff - results/query-schedules/check.json
```

**PASS.** [Program](../experiments/query-schedules/trace.py) and [output](../results/query-schedules/check.json). For F = λx q.q x and Ω and the nine ordered pairs of I, λa d.a and Ω, the one-step graph of each pending operator has 16 states before release. The checker tests the mixed contraction, absence of a whole pair with the chosen binder name, presence of an application at the root and reachability of release even in the presence of loops. Substitution rejects capture. The name test is specific to these finite inputs.

The [earlier closure machine](../experiments/matched-calls/trace.py) checks 90 runs on the first operator at depths one through five with two exterior stacks. It checks ranks and supply from all earlier generations, and the base arities up to the cut. There are 120 finite trials with 1,008 first projection pops in the final setups, varying tuple length, base, counter, exterior stack and an initial identity delay. A finite two-field catalogue delivers a literal program. The 24 stream tests check actual selector syntax on arrival and total setups, including selectors with an unused mixed-program payload carrying Ω. They unroll a finite prefix with one trial row. They do not simulate the infinite enumeration, computation of codes or arbitrary comparisons.

From `formal/` with the pinned environment active run

```sh
python3.12 ../experiments/query-schedules/trace.py --stdin | lake env lean --stdin
```

**PASS.** The question was whether every mixed pair still admits an infinite sequence of β-contractions with possibly open labels. Stack.raw and Stack.infinite use locally nameless terms, arbitrary locally closed parameters and just root contraction and lifting into a right operand. Stack.infinite uses propext and Quot.sound. Initial simplification needed explicit unfolding of the half and pair definitions. No new axioms. The projection and the general results are ordinary proofs. No full formal build.

## Resume

Start with [§4](../notes/query-schedules.md#4-an-activation-test-inside-the-open-arguments). Can the pending stack really activate all the other programs, in that **one** continuing head computation, while also storing the correct argument list for each later call? Separate demanded occurrences from occurrences accessible by unrelated paths. Establishing a bound on first queries would still leave distinct fixed classes with identical finite observations. The unrestricted count remains open.
