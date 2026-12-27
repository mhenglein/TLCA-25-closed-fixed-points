# private-test.lean

Historical Lean input for swarm/LB. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Directed.Budget
namespace FrontierResearch.LB
open T Directed.Budget
def Hit (c K : Closed) (n : Nat) : Prop :=
  ∃ p q : Nat, p + q ≤ n ∧ ∃ t, Rounds p c t ∧ Rounds q K t

theorem aliasGate (c K other : Closed) (cost : Closed → Nat)
    (diff : ¬ Beta other K)
    (yes : Hit c K (cost c) → Beta c other)
    (no : ¬ Hit c K (cost c) → Red c K) :
    Red c K ∧ ¬ Hit c K (cost c) ∧ ∃ m, cost c < m ∧ Hit c K m := by
  have neg : ¬ Hit c K (cost c) := by
    intro hit
    have wrong := yes hit
    obtain ⟨p,q,_,_,hp,hq⟩ := hit
    exact diff (wrong.symm.trans
      ((erase hp).sound.trans (erase hq).sound.symm))
  obtain ⟨m,hm⟩ := count (no neg)
  refine ⟨no neg,neg,m,?_,m,0,by omega,K,hm,.done⟩
  exact Nat.lt_of_not_ge (fun h => neg ⟨m,0,by omega,K,hm,.done⟩)

#print axioms aliasGate
end FrontierResearch.LB

```
