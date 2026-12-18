# Review of the ordered-history obstruction

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7843651605) · [Argument](../notes/ordered-origins.md) · base 53d124122f288cd2bf429f0efaa2d1ec7587549e on `codex/tlca-25-20261214`

## What needs to be invariant?

The earlier test paid at applications of a sibling stage to a tail. With the new rule the paid binder of a tail generator can disappear at its next call. Thus the older test cannot simply be replayed. A whole wrapper's application can acquire prefixes in transport. Its variable head cannot.

* An independent reader checked transport using the old additive labels alongside the new prices. The minimum includes every wrapper attainable later in the specified sibling. On restricting to a single completed field one still sees every previous candidate in a common extension. One fixed row with a literal G suffix suffices for the lower bound. In the case allowing zero prices, the uniform comparison factor is needed only **from** the all-positive starting prices of X. Neither a uniform number of prepared siblings across rows nor a two-sided estimate with zero prices is assumed.
* Another reader supplied the two-mark descent. The early tails can be unfinished on either side. Replacing the old closed payload by a fresh variable gives a field convertible to the literal field. Therefore a mark survives any path by cofinality. At a common endpoint only coincident marks yield a smaller join. If disjoint, the subsequent enlargement is used solely to force a raw match. This avoids assuming that an arbitrary tail reduct reduces back to literal G.
* Fixedness uses one supply under a binder to compare Y₀ and Y₁. Nothing in the proof requires η. In §6 the two weights of two are on separate copies of R. They do not arise by reducing an application at a free y. In particular the control checks the actual old comparison including the entire new state.

The proof uses the single-list reading and cofinality of [Nested cuts §1](../notes/nested-cuts.md#1-the-list-and-the-new-terminal), the labelled reductions of [Gate intervals §1](../notes/gate-intervals.md#1-noncrossing-without-a-normal-form), the guarded installation and landing argument of [Release balance §§1,4](../notes/release-balance.md#4-a-finite-condition-that-pays-for-every-exit). Only the additional separation conclusion uses the negative test of [Meeting prefix §§2–3](../notes/meeting-prefix.md#2-finite-data-and-repeated-choices). The injection itself needs the comparison requirements, the guards and the fact that every print equals S. These ordinary arguments do not independently implement the self-referential schedule.

## Reproduction

From the repository root with Python 3.12.4 run

```sh
python3.12 -B experiments/ordered-origins/trace.py | diff -u results/ordered-origins.txt -
```

The [trace](../experiments/ordered-origins/trace.py) uses literal D and normal test generators with I substituted for both raw expressions, as in [the previous control](../experiments/release-balance/trace.py). These test payloads are not assumed fixed. The checker in [Regular separation](../experiments/regular-separation/probe.py) compares every β step on de Bruijn terms with fresh names. The [record](../results/ordered-origins.txt) reports 1,507 priced steps, 735 duplicating, and five additional ordered steps. The two orders of the duplicated opening give precisely equal labelled endpoints. There are 104 identical interior histories in the two self-applications and 203 after opening. Checks include 177 decoded sites, rows zero through four and columns one through eight in four modes. The prices are for the particular displayed heads. Only the proof treats the full minimum. In the application-only trial all 1,771 inequalities hold, with just one strict.

Two initial test expectations were too strong. The very first application can have an extra prefix from the front and supply to Y₀. The later applications in that row need not have it. With nonuniform initial prices the first tag can come from the first R. Later tags come from copies of the second R. The proof uses boundedness.

For the two isolated proof obligations, run the pinned Lean 4.33.1 in the configured one-thread environment.

```sh
cd formal
python3.12 -B ../experiments/ordered-origins/trace.py --stdin | lake env lean --stdin
```

The declaration `project` checks monotonicity under ordered deletion including nested brackets, with no axioms. `noLanding` checks the contradiction from a single diverging row and all later bounds given monotonicity, using propext and Quot.sound. Neither declaration assumes normalizability of fixed terms or formalizes the passage from β to the hypotheses.

The [unrestricted question](../research/problem.md) is open. The argument excludes a specific family of approval rules. The missing implication for the unrestricted schedule is that an infinite sequence of exits into decoders cannot be paid for by changing the proof arms used on that route.
