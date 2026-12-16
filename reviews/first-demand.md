# First-demand checks

16 December 2026 · [Argument](../notes/first-demand.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7770460032) · Base 6ad46be

## Dependency and adversarial review

* The open mixed expression has to be placed inside the remaining F layers or the powers on the axes need to be checked explicitly. The note uses the outside layers. There is no inference of β from all closed instances of an equation.
* An independent proof reader tested an early free head at a permanent slot and the possibility that one projection stops sooner. Enough new binders refute the former. On the common term the suffix is already permanent on the shorter path. The reader rechecked the bounded comparisons, the product argument for D₂ and the simultaneous cuts on the written note. These are ordinary proofs.
* An independent check on the live operand stressed that different choices of non-live slots use different paths. Cutting just the erased slot in each path does not give a single expression with independent inputs. Section 4 tracks every group on every path before invoking confluence. The specialization at a closed term without an abstraction reduct uses only reductions of that term, so it includes terms exposing arbitrarily long application spines.
* The growth controls separate the constants. An independent test used normal decoders in the rotations. The rotated injection is a counterexample to taking a universal starting depth. It uses [C010](../research/claims/C010.md) or [A149](../research/approaches/A149.md) for the base, independently of the mixed-stack theorem. The lower bound applies to every paired exponent at the unique fixed class. The other control has paired exponent one and unbounded further depths **across** operators. This does not refute a per-operator bound.
* A106 is used for an exact normal form with all variable bindings, no holes. No conversion of an arbitrary pair of terms with equal trees follows. The graph result for paired inputs is needed only for the final extension from the ordinary tree to all observers.
* An earlier thought of inferring a global depth just from normalizability along each path fails to give a common cost. The constant can vary with the fixed choice of D₂ point as well. A no-access power is itself insufficient to count closed fixed classes.

## Does the parallel square keep both budgets?

Yes. Lean 4.33.1 via `lake env lean --stdin` in `formal/` with cached imports accepted the following on the research branch. It reported only `propext` and `Quot.sound` for `pullSlot`. The predicate can assert absence of a specified literal call. This checks only the square and its use after a bounded join.

```lean
import FrontierResearch.FastestPoint.Development
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget
open FrontierResearch.FastestPoint.Development
variable {A : Type} {m n p g : T A} {i j : Nat}

theorem stripCost (d : Rounds i m n) (e : Par m p) :
    ∃ q, Rounds i p q ∧ Par n q := by
  induction d generalizing p with
  | done => exact ⟨_,.done,e⟩
  | more a _ ih =>
    obtain ⟨q,h,k⟩ := ih (finish a)
    exact ⟨q,.more (finish e) h,k⟩

theorem slotCost (d : Rounds i m n) (e : Rounds j m p) :
    ∃ q, Rounds i p q ∧ Rounds j n q := by
  induction e generalizing n with
  | done => exact ⟨_,d,.done⟩
  | more a _ ih =>
    obtain ⟨_,b,h⟩ := stripCost d a
    obtain ⟨q,k,t⟩ := ih b
    exact ⟨q,k,.more h t⟩

theorem pullSlot {P : T A → Prop} (l : Rounds i g n) (r : Rounds i m n)
    (e : Rounds j m p) (safe : ∀ q, Rounds i p q → P q) :
    ∃ q, Rounds (i+j) g q ∧ P q := by
  obtain ⟨q,u,v⟩ := slotCost r e
  exact ⟨q,append l v,safe q u⟩
#print axioms pullSlot
```

## Finite checks

Run from the repository root with Python 3.12.

```sh
python3.12 experiments/first-demand/trace.py | diff - results/first-demand/check.json
```

The [script](../experiments/first-demand/trace.py) uses de Bruijn terms, replaying each contraction separately by fresh names. The [output](../results/first-demand/check.json) covers 186 normal form comparisons and 3,920 contractions including a growing reduction inside a discarded operand. It checks both free axes and the horizon through j = 8, the normal rotation with identity base through m = 5 and the weakly normalizing control through n = 10. The identity base checks the algebra, with no computational claim of uniqueness. The bounds are finite, and a step cap raises an error. The general count arguments, marking and transfer are outside this computation.
