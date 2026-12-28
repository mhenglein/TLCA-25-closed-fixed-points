# Wrapper equations · Lean input

28 December 2026 · [Reproduction](row-replay.md)

Independent trial. The formula tripleDiagonal applies F to x twice as two consecutive arguments. See [correction](triple.md).

SHA-256 `195067c9c3686f70cffa1a7f075a66d50f04243aa20de710014467f8afb52ff1`

```lean
import FrontierResearch.Data
import FrontierResearch.Stages
import FrontierResearch.Injective
import FrontierResearch.Relevant

namespace FrontierResearch.OwnBuild
open T Factor Data Data.E Injective
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap

def pair (x y : Closed) : Closed := Injective.box x y

theorem pairApp (x y z : Closed) :
    Beta (pair x y ·ₗ z) (z ·ₗ x ·ₗ y) := by
  unfold pair Injective.box
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel]
  exact .refl

def P (t : Closed) : Closed := pair K t
def A : Closed := K
def B : Closed := A ·ₗ A
theorem Papp (r q : Closed) : Beta (P r ·ₗ P q) ((A ·ₗ A) ·ₗ q ·ₗ r) := by
  unfold P
  apply Beta.trans (pairApp _ _ _)
  apply Beta.app (pairApp _ _ _) .refl

theorem diagPayload (r : Closed) :
    Beta (P r ·ₗ P r) (B ·ₗ r ·ₗ r) := by
  exact Papp r r

def triple (u y : Closed) : Closed :=
  lam (var none ·ₗ ren some (const (const (const u))) ·ₗ ren some y)

theorem tripleApply (u y z : Closed) :
    Beta (triple u y ·ₗ z)
      (z ·ₗ (const (const (const u))) ·ₗ y) := by
  unfold triple
  apply Beta.trans Beta.root
  simp only [sub, plug, subRen, subId]
  exact .refl

theorem tripleSelf (u y : Closed) : Beta (triple u y ·ₗ triple u y) u := by
  apply Beta.trans (tripleApply u y (triple u y))
  apply Beta.trans (Beta.app (tripleApply u y _) .refl)
  apply Beta.trans (Beta.app (Beta.app (constApply (const (const u)) _) .refl) .refl)
  apply Beta.trans (Beta.app (constApply (const u) _) .refl)
  exact constApply u _

theorem tripleDiagonal (F x : Closed)
    (h : Beta (triple (F ·ₗ x ·ₗ x) x) x) :
    Beta (F ·ₗ x ·ₗ x) (x ·ₗ x) := by
  have hh := Beta.app h h
  exact (tripleSelf _ _).symm.trans hh

def H (c : Closed) : Closed :=
  lam (lam (var none ·ₗ
    ren (fun e : Empty => some (some e)) (const (const (const c))) ·ₗ
    var (some none)))

def gen (H : Closed) : Closed :=
  lam (lam (ren (fun e : Empty => some (some e)) H ·ₗ
    (var (some none) ·ₗ var (some none) ·ₗ var none)))

def seed (H t : Closed) : Closed := gen H ·ₗ gen H ·ₗ t

theorem genApply (H r t : Closed) :
    Beta (gen H ·ₗ r ·ₗ t) (H ·ₗ (r ·ₗ r ·ₗ t)) := by
  unfold gen
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  simp only [sub, up, plug, subRen, subId]
  have e : sub (fun x : Empty => ren some (var x)) H = ren some H := by
    rw [← renSub, subId]
  rw [e]
  rw [cancel]
  exact .refl

theorem seedUnroll (H t : Closed) :
    Beta (seed H t) (H ·ₗ seed H t) := by
  unfold seed
  exact genApply H (gen H) t

end FrontierResearch.OwnBuild
```
