# Checks for paired guards

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7789379518) · [First proposal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7789493910) · [Separation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7789593475) · [Proof](../notes/paired-guards.md) · Base c53d715a3ee17e6149b1d83974a8d6eb3e8fc248 on codex/tlca-25-20261214.

## Review of dependencies and failed tests

* The proposed implication from two matching pairs to the crossed pairs fails by §7. The example even excludes old periodicity on one coordinate at **every** input outside the given classes. It still admits infinitely many actual fixed points. Equating the count for the old test with that for the new feedback would be circular.
* An attempt to extend [the tagged diamond](../notes/local-erasure.md#6-simultaneous-changes-to-tagged-calls) by showing that no forward change takes A to B cannot work in general. At the original F both uniform tagged fixed-point choices already specialize to A by [Fixed guesses](../notes/fixed-portfolios.md), so a forward change to B is allowed. The new argument uses H itself and both actual equations.
* In extracting a row, two independent reductions can leave *different* reducts of the inputs at repeated sites. The open join allows just that. One independent reader checked the extraction through the pending last binder, variable scopes, the impossibility of hiding the guard and preservation of the tail test under zero changes. The pair binder variable cannot occur free in a row.
* No argument about arbitrary programs staying literally unchanged is available. In particular a future print may depend on a side call. A second review checked the use of the original B reduct to follow one particular old wrapper while allowing changes at zeros. Any exposed packet receives its own reference history. The live call K needs a separate wrapper because it can reach an abstraction. Normal tags are unnecessary since the full payload t is recovered from the two arguments at the variable head.
* The offset construction came from trying to use a nonrepeating update inside a productive expression. Measuring every pop would miscount the active binder of [Fixed guesses §3](../notes/fixed-portfolios.md#the-local-comparison). Inspect the argument about to be popped from a stack of exactly two. The D term has an extra dummy binder for this purpose. A finite reduction can delete even a measured visit. Hence the two eventual quantifiers in §5, including existence of a reduct with no other measured classes on its tail. A separate readback of §§5–7 checked the confluence directions, pruned matches, level minimum and use of [C021](../research/claims/C021.md).
* The conclusion needs these particular low prints. It gives no universal method for selecting a third point from arbitrary fixed pairs, and [Q001](../research/questions/Q001.md) is open.

## Direct controls

Run `python3.12 experiments/paired-guards/trace.py | diff - results/paired-guards/check.json`. Python 3.12.4, deterministic. [Script](../experiments/paired-guards/trace.py) · [Output](../results/paired-guards/check.json).

The packet uses the previous [constant list control](../experiments/fixed-portfolios/trace.py). Each sample row has an old slot in its first child stage and an extra root slot calling the *other* coordinate. For each coordinate and t = I,K,Ω, check five successive pending stops with unchanged last argument. Expose the pack, then join replacing the whole pack to replacing just its content by a call followed by I. These are six direct joins. The rows are tests of the recursion equations only. The controls do not need the named-pair hypothesis.

Check the three-pop trace with three initial states, including the constant case, with and without the extra binder at f. Also try every one-step choice at the start and zero to three extra f prefixes. At each of 522 layers, project the finite leading sequence of pair fields determining the state or check absence of any measured pop in an extra prefix. Six two-step reductions deliberately delete the first measured visit. Check its successor's state. The projections use actual β-steps. Each of 18,234 contractions was compared with fresh-name substitution. Both substitution checks share selected positions. These computations do not test arbitrary redex histories, the infinite quantifiers or the self-referential decoder.

SHA-256 for source, imports and result

```text
af417128632e8911987625494bb9cbd097be240276851cc555db469f2eb7ee92  experiments/paired-guards/trace.py
0f049d4ffc845db6c38682c68aafe29bbdc76c00c2fed77ab0977db8852fe489  experiments/fixed-portfolios/trace.py
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
1c34ea694c634060c0c8dfdd0b7d760d9d106f2510d4cd12ddda8f4be5008ce0  experiments/exit-diamond/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
2e829d5af89b1a7fe2e7cb32628988cb8cca872262954867e20798eecd526efc  results/paired-guards/check.json
```

## Focused Lean check

In §7 can we follow the new front at a join to an ordinary list even though the starting stage already has a nonempty tail? Pipe the following to `lake env lean --stdin` in `formal/`. Lean 4.33.1 with one thread passed. `#print axioms` gave `propext` and `Quot.sound`. The witness is the other original payload or a literal endpoint, by [Source and descend](../formal/FrontierResearch/Directed/Project.lean). This checks only projection of that payload. No new formal files or full build. The other arguments, including the injection and the infinite operand comparison, are ordinary proofs.

```lean
import FrontierResearch.Directed.Project
namespace FrontierResearch.Directed.Project
open T Stages Recurrence Budget
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
def modified (c : Data) (P X : Closed) :=
  lam (stage c 0 P (item c 1 X ·ₗ gAt c 0))
theorem frontWitness {c : Data} {P X Y : Closed}
    (h : Beta (modified c P X) (lam (item c 0 Y))) :
    ∃ M, Source c Y M ∧ Beta P M := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  obtain ⟨u,rfl,a⟩ := Shorten.binder l
  obtain ⟨_,e,b⟩ := Shorten.binder r
  cases lam.inj e
  obtain ⟨i,d⟩ := Budget.count a
  obtain ⟨M,s,z,q,w⟩ := (descend c i P Y u).1
    (.inl rfl) (.inl rfl) .nil d b
  exact ⟨M,s,churchRosser.mpr ⟨z,erase q,w⟩⟩
#print axioms frontWitness
end FrontierResearch.Directed.Project
```
