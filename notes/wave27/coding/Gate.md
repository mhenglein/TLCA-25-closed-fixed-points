# Gate · Lean input

Every nonempty application tree with the indicated Ω leaves yields infinitely many fixed classes. Passed with warnings treated as errors.

[Transcript](../../../results/wave27/coding/Gate.txt) · [Replay](../README.md#replay) · SHA-256 `33d82e456e7da101754f65e1b117db94849e17b7947d6be4685dc5ad500079a2`

```lean
import FrontierResearch.Guard
/- The two direct Ω controls have infinitely many fixed classes.
   The same proof covers every full binary application tree of copies. -/
namespace FrontierResearch.Wave27Gate
open T Relevant Guard
local infixl:70 " ·ₗ " => T.app

def delta : Body := lam (var none ·ₗ var none)
def row : Body := (delta ·ₗ delta) ·ₗ const (var none)

inductive Copies : Body → Prop
  | one : Copies row
  | join {m n} : Copies m → Copies n → Copies (m ·ₗ n)

theorem covered (m : Body) (h : Copies m) : Safe none m ∧ Uses none m := by
  induction h with
  | one =>
    have d : Safe none delta := ⟨.inl (.inl rfl), True.intro, True.intro⟩
    exact ⟨⟨⟨d,d⟩,.inr rfl,True.intro⟩,.inr rfl⟩
  | join _ _ a b => exact ⟨⟨a.1,b.1⟩,.inl a.2⟩

theorem many (m : Body) (h : Copies m) : Infinite (lam m) :=
  Guard.infinite (covered m h).1 (covered m h).2

theorem single : Infinite (lam row) := many _ .one
theorem duplicate : Infinite (lam (row ·ₗ row)) := many _ (.join .one .one)

#print axioms many
#print axioms single
#print axioms duplicate
end FrontierResearch.Wave27Gate
```
