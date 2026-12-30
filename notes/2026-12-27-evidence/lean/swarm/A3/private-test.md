# private-test.lean

Historical Lean input for swarm/A3. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.WeakHead
namespace A3
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
set_option autoImplicit false
variable {A : Type}
def r : T A := lam (lam (app (app (var (some none)) (var (some none))) (var none)))
def t : T A := app r r
def u : T A := lam (app t (var none))
theorem first : Head (t : T A) u := Head.root
theorem second (x : T A) : Head (app u x) (app t x) := Head.root
theorem cycle {m n x : T A} (p : Path m n)
    (e : m = app t x ∨ m = app u x) : n = app t x ∨ n = app u x := by
  induction p with
  | refl => exact e
  | step h _ ih =>
    apply ih
    rcases e with rfl | rfl
    · exact .inr (h.det (.left first))
    · exact .inl (h.det (second _))
theorem lamEnd {b : T (Option A)} {n : T A} (p : Red (lam b) n) :
    ∃ c, n = lam c := by
  obtain ⟨_,h,k⟩ := factor p
  cases h with
  | refl => cases k; exact ⟨_,rfl⟩
  | step h _ => cases h
theorem retain {x n : T A} (p : Red (app t x) n) :
    ∃ h w b, n = app h w ∧ Red x w ∧ Red h (lam b) := by
  obtain ⟨_,q,k⟩ := factor p
  rcases cycle q (.inl rfl) with rfl | rfl
  · cases k with
    | app l g =>
      obtain ⟨_,a,b⟩ := l.red.confluent (.step first.par .refl)
      obtain ⟨_,rfl⟩ := lamEnd b
      exact ⟨_,_,_,rfl,g,a⟩
  · cases k with
    | app l g =>
      obtain ⟨_,rfl⟩ := lamEnd l.red
      exact ⟨_,_,_,rfl,g,.refl⟩
#print axioms A3.retain
end A3

```
