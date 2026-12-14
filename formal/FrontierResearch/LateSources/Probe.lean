import FrontierResearch.InnerDelay.Paths
import FrontierResearch.FastestPoint.Development

/-! A test that can be passed before a computation has chosen its output.
Only a binder target permits the final beta step. -/
namespace FrontierResearch.LateSources.Probe
open T Stages Directed.Budget FastestPoint.Development
set_option autoImplicit false
variable {X Y R : Closed} {u v : Body} {b : Nat}

def Zero (X : Closed) : Prop := ∀ t, ¬ Red X (lam t)
def wrap (R : Closed) : Closed := lam (app (w R) a)

theorem inert (z : Zero R) {t} (p : Red (w R) (lam t)) : False := by
  obtain ⟨x,g,e⟩ := Recurrence.unrename R p
  cases x with
  | var | app => contradiction
  | lam _ => exact z _ g

theorem retained (z : Zero R) (p : Red (wrap R) X) :
    ∃ t : Body, X = lam (app t a) := by
  obtain ⟨_,rfl,d⟩ := Shorten.binder p
  obtain ⟨_,q⟩ := Directed.Budget.count d
  obtain ⟨_,_,rfl,_,h⟩ := inertApp q (inert z)
  have e : Rigid a := by intro _ f; cases f; rfl
  rw [e.eq (erase h)]
  exact ⟨_,rfl⟩

theorem reaches (z : Zero R) (e : Beta X (wrap R)) :
    ∃ t : Body, Red X (lam (app t a)) := by
  obtain ⟨_,p,q⟩ := churchRosser.mp e
  obtain ⟨_,rfl⟩ := retained z q
  exact ⟨_,p⟩

theorem head (e : Beta X (wrap R)) : ∃ t, WeakHead.Path X (lam t) := by
  obtain ⟨_,p,q⟩ := churchRosser.mp e
  obtain ⟨_,rfl,_⟩ := Shorten.binder q
  obtain ⟨_,w,d⟩ := WeakHead.factor p
  cases d with
  | lam _ => exact ⟨_,w⟩

theorem unwrap (p : Red R (lam u)) : Red (wrap R) (lam u) := by
  have d : Red (w R) (w (lam u)) := p.map (fun t => t.rename some)
  refine Red.lam ((d.app (.refl (m := a))).trans ?_)
  rw [w,ren]
  have e : sub (plug a) (ren (Option.map some) u) = u := by
    rw [subRen]
    have k : (fun x : Option Empty => plug a (Option.map some x)) = var := by
      funext x
      cases x with
      | none => rfl
      | some x => exact nomatch x
    rw [k,subId]
  exact .step (.root (.refl _) (.refl _)) (e.symm ▸ .refl)

theorem target (e : Beta R Y) (p : Red Y (lam u)) : Beta (wrap R) Y := by
  obtain ⟨_,h,q⟩ := churchRosser.mp (e.trans p.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder q
  exact (unwrap h).sound.trans ((p.trans q).sound.symm)

/-- The single canonical endpoint at budget b. -/
def peak : Nat → Closed → Closed
  | 0, x => x
  | i+1, x => peak i (dev x)

theorem toward (b : Nat) (X : Closed) : Rounds b X (peak b X) := by
  induction b generalizing X with
  | zero => exact .done
  | succ i ih => exact .more (all X) (ih _)

theorem exactCost : Compare b X Y ↔ Red Y (peak b X) := by
  constructor
  · induction b generalizing X with
    | zero =>
      rintro ⟨_,p,q⟩
      cases p
      exact q
    | succ n ih =>
      rintro ⟨_,p,q⟩
      cases p with
      | more r s =>
        obtain ⟨_,f,g⟩ := rectangle s (.step (finish r) .refl)
        exact ih ⟨_,f,q.trans g⟩
  · exact fun h => ⟨_,toward b X,h⟩

end FrontierResearch.LateSources.Probe
