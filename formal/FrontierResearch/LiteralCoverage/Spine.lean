import FrontierResearch.FastestPoint.Development
import FrontierResearch.LiteralCoverage.Exact

/-! Synchronize all copies of a zero by taking complete developments.
Only the outside context will subsequently depend on the directed join. -/
namespace FrontierResearch.LiteralCoverage.Spine
open T Directed.Budget FastestPoint.Development
set_option autoImplicit false
variable {A B : Type} {s : A → T B} {m : T Unit} {W X Y : Closed} {i : Nat}

def NoBinder (s : A → T B) :=
  ∀ x b, s x ≠ lam b

theorem lift (h : NoBinder s) : NoBinder (up s) := by
  rintro (_|x) b p
  · cases p
  · rw [up] at p
    cases e : s x with
    | var | app => rw [e] at p; cases p
    | lam => exact h _ _ e

theorem raised (s : A → T B) :
    (fun x => dev (up s x)) = up (fun x => dev (s x)) := by
  funext x
  cases x with
  | none => rfl
  | some x => exact devRen _ _

theorem pass (h : NoBinder s) (t : T A) :
    dev (sub s t) = sub (fun x => dev (s x)) (dev t) := by
  induction t generalizing B with
  | var => rfl
  | lam _ ih =>
    rw [sub,dev,dev,sub,ih (lift h),raised]
  | app a b l r =>
    cases a with
    | var x =>
      change dev (app (s x) (sub s b)) = app (dev (s x)) (sub _ (dev b))
      rw [← r h]
      cases e : s x with
      | lam => exact (h _ _ e).elim
      | var | app => rfl
    | app u v =>
      change app (dev (sub s (app u v))) (dev (sub s b)) =
        app (sub _ (dev (app u v))) (sub _ (dev b))
      rw [l h,r h]
    | lam u =>
      rw [sub,sub,dev,dev,contractSub,r h]
      simp only [sub,dev] at l
      rw [T.lam.inj (l h)]

theorem insert (m : T Unit) (h : Red X Y) :
    Red (sub (fun _ => X) m) (sub (fun _ => Y) m) :=
  h.map (f := fun U => sub (fun _ => U) m)
    (fun p => (Par.refl m).subst (fun _ => p))

/-- A directed comparison exposes an actual open reduct, with every copy
of the argument filled by the same reduct. No persistence hypothesis. -/
theorem sync (z : OpenLabels.Wait.Zero X)
    (p : Compare i (sub (fun _ => X) m) W) :
    ∃ a Y, Red m a ∧ Red X Y ∧ Red W (sub (fun _ => Y) a) := by
  induction i generalizing m X with
  | zero =>
    obtain ⟨_,h,r⟩ := p
    cases h
    exact ⟨_,_,.refl,.refl,r⟩
  | succ i ih =>
    obtain ⟨_,h,r⟩ := p
    cases h with
    | more u v =>
      obtain ⟨_,f,g⟩ := rectangle v (.step (finish u) .refl)
      have d : NoBinder (fun _ : Unit => X) :=
        fun _ _ e => z _ (by rw [← e]; exact .refl)
      rw [pass d] at f
      have k : OpenLabels.Wait.Zero (dev X) :=
        fun _ t => z _ (.step (all X) t)
      obtain ⟨_,_,b,c,t⟩ := ih (m := dev m) k ⟨_,f,r.trans g⟩
      exact ⟨_,_,.step (all m) b,.step (all X) c,t⟩

theorem meet (z : OpenLabels.Wait.Zero X) (b : Beta (sub (fun _ => X) m) W) :
    ∃ Y, Red X Y ∧ ∃ a, Red m a ∧ Red W (sub (fun _ => Y) a) := by
  obtain ⟨_,p⟩ := compareIff.mp b
  obtain ⟨_,_,r,w,v⟩ := sync z p
  exact ⟨_,w,_,r,v⟩

end FrontierResearch.LiteralCoverage.Spine
