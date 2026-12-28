# Same-tag repeat control · Lean input

28 December 2026 · [Reproduction](row-replay.md)

Checks one strict schedule and shows why separation of different tags alone cannot settle the dynamics. See [challenges](challenges.md).

SHA-256 `0ea223897185b1839ae03a86782f5b6a7de7cac33b56dc8d1946aab57cc01b67`

```lean
import FrontierResearch.Injective

namespace FrontierResearch.J28HistoryWitness

/- A tiny set model records the exact logical limitation of the W_n lemma:
   non-hit at the designated depth does not imply nonperiodicity. -/
def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => f (iterate f n x)

def identity : Nat → Nat := fun x => x

theorem identity_iter (n x : Nat) : iterate identity n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate, identity, ih]

theorem designated_nonhit (n : Nat) : iterate identity n (n+1) ≠ 0 := by
  simp [identity_iter]

theorem same_tag_repeat (n : Nat) :
    iterate identity 0 (n+1) = iterate identity 1 (n+1) := by
  simp [identity_iter]

/- Strict scheduling is the only arithmetic needed by the first-exception
   reduction: the selected witness index is positive. -/
theorem strict_index (i j l : Nat) (h : i < j) : 0 < j - i + l := by
  omega

end FrontierResearch.J28HistoryWitness
```
