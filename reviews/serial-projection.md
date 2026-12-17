# Review of repeated projection inside one print

17 December 2026 · [Note](../notes/serial-projection.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7790092382) · [Intermediate finding](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7790426433)

**Verdict.** The counterexample to a bound on projected chains and the comparison of directed prices are ordinary results. The application to the two-list printer uses the earlier gate and route arguments as stated. Q001 remains open. These files are additional evidence on the research branch, based on 08a5dbef8d0ca33a4fca32121216bbff6b8afaba.

## Adversarial tests

* Initial attempts to bound the register by its index, by just one sign in its binder histories, by requiring both signs and by requiring direct reuse of the returned identity all failed. In a separate accumulator example one can pay before copying a datum down the stages. That changes the generator and does not test the actual B. A cycling application using λz.I I can reuse the returned binder forever without even changing its unlabelled term. The growing pair example in §§3–4 instead gives a lower bound at a join and reaches an actual site. The work is after decoding, not a shortcut through the initial guard.
* An independent projection review checked the common stamps on copies, inclusion at a deleted coincidence and the role of closed sites. Dropping an exterior substitution can increase the price for arbitrary open templates. Section 2 gives the I K control. A second check used exterior-only waves to keep exactly the scheduled work inside the payloads. Completing all redexes in each payload regardless of their schedule would be unwarranted for the chain price.
* Two independent written readbacks checked §§1–3 and the orientation of the minimum, and §§3–6 including coverage of the particular trial and the whole-field lower bound. The direction matters. The arbitrary decoder cost at the terminal is on the A arm. The application to an unrestricted negative trial requires the distinguished child and its transported choices. A best join at the datum need not restrict from a best join at the entire key.
* The fifth failed inference was from unbounded expense on the first comparison to a large saving on the second. The direct return at every X(r) rules this out in the control. Further work should test (3) on arbitrary advanced slots. Neither a cycle detector confined to the datum nor a new bound on the number of openings addresses that question.

## Run the controls

Use Python 3.12.4 from the repository root.

```sh
python3.12 experiments/serial-projection/trace.py | diff - results/serial-projection/check.json
```

The [script](../experiments/serial-projection/trace.py) uses the earlier de Bruijn residual squares and ordered labels. Each labelled contraction is also compared with the unlabelled substitution in the earlier evaluator. Fresh negative numbers distinguish actual events. Inspecting bracket contents checks both transmissions rather than just the height of a word.

The [result](../results/serial-projection/check.json) records 224 labelled squares for seven turns, seven linked events in each of two copies, all 1,070 individual orders reducing sʲ(T) at 0 ≤ j ≤ 5, and all 315 suffix orders for a simple normal open decoder at indices 0 through 4. There were 1,231 edges in those suffix trees. The controller test keeps the actual update and Ω application and uses passive pairs in place of the surrounding lists. The release test uses a small terminating decoder. Neither test implements the self-referential enumerator.

SHA-256 values before commit

```
eec4f5b9cac236ba1f48de648537b52237a90efe27ffc32e925c529c111380ea  notes/serial-projection.md
554609dbb261c8528799f047f3ccaad09a53884021bdc3e468f72d32418e6424  experiments/serial-projection/trace.py
13f33a0589a8317e0c16ddc41c8d5b872c6f3295735b5795a144933daa4ee642  results/serial-projection/check.json
```

## Lean check

Can a stuttering parallel path under the binder compress the fully peeled identity spine in §3? Lean 4.33.1, one thread, from `formal/` with `lake env lean --stdin`. The following input passed. The only printed dependency for `Serial.serial` was `propext`. This checks the parallel lower bound after peeling. It does not check the two-mark price, the arbitrary joins or the list construction. No full formal build.

```lean
import FrontierResearch.Directed.Delay
open FrontierResearch T Factor Directed.Budget Directed.Delay
namespace Serial
variable {α : Type}
def run : Nat → T α
  | 0 => I
  | k+1 => app (run k) I

theorem tick (k : Nat) (u : T α) (s : Par (run (k+1)) u) :
    u = run (k+1) ∨ u = run k := by
  induction k generalizing u with
  | zero =>
    cases s with
    | app a b =>
      left
      rw [normalRigid (m := I) rfl a, normalRigid (m := I) rfl b]
      rfl
    | root a b =>
      right
      cases a
      rw [normalRigid (m := I) rfl b]
      rfl
  | succ k ih =>
    cases s with
    | app a b =>
      rw [normalRigid (m := I) rfl b]
      rcases ih _ a with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem serial {k i : Nat} (s : Rounds i (lam (run k) : T α) (lam I)) : k ≤ i := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => cases s
  | succ i ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      cases s with
      | more a b =>
        cases a with
        | lam r =>
          rcases tick k _ r with rfl|rfl
          · exact Nat.le.step (ih b)
          · exact Nat.succ_le_succ (ih b)
#print axioms Serial.serial
end Serial
```
