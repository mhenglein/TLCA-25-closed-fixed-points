# Checks for the sequence of guarded operators

16 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7789027465) · [Proof](../notes/fixed-portfolios.md) · Base 82f745a8c372773390ded145ba37250714e0349a on codex/tlca-25-20261214.

## Proof dependencies and attempted failures

1. The strong diagonal of [Uniform tuples §3](../notes/uniform-tuples.md#3-a-sharp-number-of-proposals) needs a prescribed value even in the divergent branch. Requiring evidence of a fixed hit avoids that premise. [A110](../notes/finite-templates.md) supplies the guard and actual list. The new default is a tagged X₀, so its pack already gives a fixed link. The decoder outputs syntax to apply to the literal tuple, allowing the open operation to be restored. A bare interpreter returning an arbitrary β-equivalent closed result need not preserve this form at a small endpoint.
2. Admitting an endpoint whose image is prescribed could make cancellation circular. For each accepted trial use only realization, the period certificate and the defining fixedness of X₀. They prove the printed equality **before** using cancellation on arbitrary inputs. An independent readback checked the simultaneous program indices, this order of implications and the last operand test on the actual keyed index. Distinctness of two tags on their own would not establish distinctness of the points.
3. The [A110 masks](../notes/finite-templates.md#projection-at-the-guard) forget a completed application's interior. That suffices for the open head alternatives, but would not justify the interval comparison. The retained child here is at the literal reduct. The [A047 stage argument](../research/approaches/A047.md#2-follow-one-input-of-a-list-classifier) was checked against the [pending case](../formal/FrontierResearch/Directed/Project.lean) for a fresh placeholder. The extra conclusion about levels counts each child descent, including a pending final binder. It does not bound the number of whole head blocks by the current depth of the old payload. At an agreement the common child can still be open in the enclosing environment. Applying induction on size after closing a child by substituting the environment would be unjustified.
4. Two independent checks of the raw comparison and the written proof examined pending cases, the two possible readings of the active abstraction, the direction of the lookup after a temporary pop, capture and the comparison at different periods. In particular f and λu.f u are permitted readings at the same raw abstraction. Identifying them in β would be invalid. The two executions pass to the same stored operand. At a disagreement the opposing print is closed so the child really can be compared in isolation. At the earlier terminal the whole anchor is closed, and the comparison of intervals uses [noncrossing](../notes/exit-diamond.md#3-all-reducts-at-once) on two open reducts of the same expression.
5. At a single index a constant can give a further fixed point by containing the whole guard. In the oracle argument, at most one **extra** answer on its own would not justify avoiding the first positive search result. We use that an extra answer precludes even a named hit at any other index. An independent readback also checked the fresh-symbol tree, including after insertion of earlier choices and of the rule excluding proper periods. The theory with equations in two interpretations is a computably enumerable witness. There is no decision procedure for its entire diagram.

## Bounded controls

From the repository root run `python3.12 experiments/fixed-portfolios/trace.py | diff - results/fixed-portfolios/check.json`. Python 3.12.4, no seed. [Source](../experiments/fixed-portfolios/trace.py) and [result](../results/fixed-portfolios/check.json).

The [literal generators](../research/approaches/A047.md#2-follow-one-input-of-a-list-classifier) use keyed indices and a constant endpoint function in these controls. At the first three levels, check each initial stop before the eight front or six terminal head steps. At each stop try each possible one-step contraction anywhere and check syntactically for a unique placeholder, the same pack and free observation head. Test the final states directly against their formulas. Finishing the two prints and specializing the placeholder to I gives the same syntax with different old positions. This is why the proof needs the earlier colours. The checks see 2,010 wrapper occurrences including 1,962 single-step trials. Separately compare free f with the exposed binder on a common argument at nine lengths and four amounts of wrapping. The lexical machine and actual β-checks after application give the same result in all 36 cases. Each of 2,106 contractions was checked after erasure via de Bruijn and fresh-name substitution.

The same traversal identifies the placeholder on both paths. The lexical runs use the same machine. These checks exercise real reductions, but do not enumerate arbitrary histories or execute the self-referential trial program. They cannot prove the separation theorem.

SHA-256 of the source, dependencies and result

```text
0f049d4ffc845db6c38682c68aafe29bbdc76c00c2fed77ab0977db8852fe489  experiments/fixed-portfolios/trace.py
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
1c34ea694c634060c0c8dfdd0b7d760d9d106f2510d4cd12ddda8f4be5008ce0  experiments/exit-diamond/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
3979bb6f8cd2c9548ed472956a591019c6d3b55257a086ce86bcf7c9d11ec8b5  results/fixed-portfolios/check.json
```

## Focused Lean check

Can we derive injectivity from the periodic links **before** using injectivity to transfer a period to a tail? From `formal/` pipe this block to `lake env lean --stdin`. Lean 4.33.1, one thread. Both results passed with no axioms. The first uses [cancellation on periodic points](../formal/FrontierResearch/Injective.lean#L68). Its hypotheses stand for realization and exactness of the packed links, applied to the actual arguments of F. The second uses cancellation on arbitrary inputs. This verifies only the order and logic of the two implications. The construction and the common-path comparison are ordinary proofs. No formal files or full build.

```lean
import FrontierResearch.Injective
namespace FrontierResearch.FixedPortfolios
open T Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F : Closed}
def Cancels (F : Closed) :=
  ∀ ⦃u v : Closed⦄, Beta (F ·ₗ u) (F ·ₗ v) → Beta u v
theorem fromLinks (L : Closed → Closed → Prop)
    (realize : ∀ u v, L u v → Beta (F ·ₗ u) (F ·ₗ v))
    (returns : ∀ u v, L u v → Periodic F u ∧ Periodic F v)
    (exactOn : (∀ u v, L u v → Beta u v) → Cancels F) :
    Cancels F := by
  apply exactOn
  intro u v h
  exact cancelPeriodic (returns u v h).1 (returns u v h).2 (realize u v h)
theorem peel (c : Cancels F) {x y : Closed} {d : Nat}
    (eq : Beta x (F ·ₗ y)) (h : Beta (it F d x) x) :
    Beta (it F d y) y := by
  have g := (itCongr (Beta.refl : Beta F F) d eq).symm.trans (h.trans eq)
  have a : it F d (F ·ₗ y) = F ·ₗ it F d y := by
    clear g h
    induction d with
    | zero => rfl
    | succ j ih => exact congrArg (T.app F) ih
  rw [a] at g
  exact c g
#print axioms fromLinks
#print axioms peel
end FrontierResearch.FixedPortfolios
```
