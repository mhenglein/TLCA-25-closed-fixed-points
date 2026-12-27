# height-two.lean

Historical Lean input for coordinator/action-check. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
namespace ActionCheck
-- Row translations on a chosen finite comparison, after fixing both recipes.
-- Integer formulas are used only where all required pushes survive.
structure Move where
  outer : Int
  inner : Int → Int

def run (m : Move) (p : Int × Int) := (p.1 + m.outer, p.2 + m.inner p.1)
def rev (m : Move) : Move := ⟨-m.outer, fun i => -(m.inner (i-m.outer))⟩
def seq (m n : Move) : Move :=
  ⟨m.outer + n.outer, fun i => m.inner i + n.inner (i + m.outer)⟩
def comm (m n : Move) := seq (seq (seq m n) (rev m)) (rev n)
def chart (m : Move) (a b : Int → Int) : Move :=
  ⟨m.outer, fun i => -a i + m.inner i + b (i + m.outer)⟩

theorem compose (m n : Move) (p : Int × Int) :
    run (seq m n) p = run n (run m p) := by
  simp only [run,seq,Int.add_assoc]
theorem reversePrepared (m : Move) (a b : Int → Int) (p : Int × Int) :
    run (chart (rev m) b a) (run (chart m a b) p) = p := by
  rcases p with ⟨i,j⟩
  simp only [run,chart,rev,Int.add_sub_cancel,Int.add_neg_cancel_right]
  apply Prod.ext <;> simp only <;> omega
theorem zeroOuter (m n : Move) : (comm m n).outer = 0 := by
  simp only [comm,seq,rev]
  omega
theorem second (m n : Move) (h : m.outer = 0) (k : n.outer = 0)
    (p : Int × Int) : run (comm m n) p = p := by
  rcases p with ⟨i,j⟩
  simp only [run,comm,seq,rev,h,k,Int.add_zero,Int.neg_zero,Int.sub_zero]
  apply Prod.ext <;> simp only <;> omega
theorem wrongRow :
    run ⟨-1,fun i => -i⟩ (run ⟨1,fun i => i⟩ (10,30)) = (10,29) := by decide
#print axioms ActionCheck.compose
#print axioms ActionCheck.reversePrepared
#print axioms ActionCheck.zeroOuter
#print axioms ActionCheck.second
#print axioms ActionCheck.wrongRow
end ActionCheck

```
