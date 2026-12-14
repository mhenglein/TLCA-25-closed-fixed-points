import FrontierResearch.ClosedChoices.Mark
import FrontierResearch.FixedDescent.Saturation

/-! The open law, all closed instances and the two tests differ.
    The classifier keeps the variable at an open argument even when
    all its closed values coincide. -/
namespace FrontierResearch.ClosedChoices.Strict
open T WeakHead Stages Choices FixedDescent.Saturation Recurrence Factor Mark
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C X Y Z R : Closed} {p q : Stages.Body}

open DuplicationGroups.Unary (Productive)
open Injective (it Periodic)

theorem noConstant (m : Stages.Data) (Y : Closed) :
    ¬ Beta (call (classifier m)) (ren some Y) := by
  intro e
  let p := lam (body m)
  let u := sub (plug fresh) (ren (Option.map some) p)
  have r : Beta (call (classifier m)) u := Beta.root
  obtain ⟨_,l,t⟩ := churchRosser.mp (r.symm.trans e)
  obtain ⟨V,_,rfl⟩ := unrename _ t
  obtain ⟨menu⟩ := enumerate
  obtain ⟨D,_,d⟩ := front menu (nodes V)
  have h := Probes.subRed (plug D) l
  unfold u at h
  rw [contractSub,cancel] at h
  have a : sub (up (plug D)) (ren (Option.map some) p) = p :=
    T.lam.inj (cancel (lam p) D)
  rw [a] at h
  change Red (Shorten.out (body m) D) V at h
  rw [outBody] at h
  obtain ⟨b,rfl,q⟩ := Shorten.binder h
  exact (retain m d b).1 (.inl rfl) q (smallLacks _ (m := lam b) (Nat.le_refl _))

theorem flat :
    ∃ J : Closed, (∀ X : Closed, Beta (J ·ₗ X) (J ·ₗ ident)) ∧
      ∀ Y : Closed, ¬ Beta (call J) (ren some Y) := by
  have s : Histories.Search (fun _ => True) :=
    ⟨fun _ _ => Data.D.z,.fixed _,fun _ => ⟨fun _ => ⟨Data.D.z,rfl⟩,fun _ => trivial⟩⟩
  obtain ⟨m,_,b,c⟩ := JointImages.Block.menu (u := ident) s (fun _ _ => trivial) trivial
  have common (X : Closed) : Beta (classifier m ·ₗ X) (classifier m ·ₗ entry m 0) := by
    obtain ⟨k,e⟩ := c X trivial
    exact (Beta.app .refl e.symm).trans ((Links.realize m k).trans (.app .refl (b k)))
  exact ⟨classifier m,fun X => (common X).trans (common _).symm,noConstant m⟩

theorem strong :
    ∃ Y : Closed, (∀ C, Fixed C (Y ·ₗ C)) ∧
      (∀ k, ¬ Beta (it fresh (k+1) (call Y)) (call Y)) ∧ ¬ Fpc Y := by
  obtain ⟨J,h,t⟩ := flat
  let u := call J
  let v := ren some (J ·ₗ ident)
  let Y := Mark.choose u v
  have miss (k : Nat) : ¬ Beta (it fresh (k+1) (call Y)) (call Y) := by
    intro e
    have a := underBinder (tag fresh u v)
    have b : ∀ i, Beta (it fresh i (call Y)) (it fresh i (tag fresh u v)) := by
      intro i
      induction i with
      | zero => exact a
      | succ _ ih => exact .app .refl ih
    exact t _ (necessary (Address.inertVar none) k ((b _).symm.trans (e.trans a)))
  refine ⟨Y,?_,miss,fun e => miss 0 e.symm⟩
  intro C
  apply Mark.transfer (mark u v C).symm
  apply good
  simpa only [u,v,call,sub,cancel,fresh,plug] using h C
/-- A witness that passes the two probes but has no period at Ω I. -/
theorem weak :
    ∃ Y : Closed, Fixed omegaTerm (Y ·ₗ omegaTerm) ∧
      Fixed Peel.second (Y ·ₗ Peel.second) ∧ Peel.Pass Y ∧
      ¬ Periodic (omegaTerm ·ₗ ident) (Y ·ₗ (omegaTerm ·ₗ ident)) := by
  obtain ⟨y,_,s,d⟩ := realizes (DeedBox.Missed.listSearch [omegaTerm,Peel.second])
    (DeedBox.Missed.listClosed _)
  have a := s omegaTerm ⟨_,List.mem_cons_self,.refl⟩
  have b := s Peel.second ⟨_,by simp,.refl⟩
  refine ⟨y,a,b,⟨⟨0,a⟩,⟨0,b⟩⟩,?_⟩
  intro h
  obtain ⟨z,u,v⟩ := d _ (Address.inertApp Address.omegaInert _) h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl
  · obtain ⟨_,l,r⟩ := churchRosser.mp v
    rw [Bohm.omegaRigid.eq r] at l
    obtain ⟨_,_,e,_,t,_⟩ := Orbit.separate Address.omegaInert l
    rw [Bohm.omegaRigid.eq t] at e
    cases (app.inj e).1
  exact Probes.omegaNotI (Orbit.cancelArg Address.omegaInert v.symm)

end FrontierResearch.ClosedChoices.Strict
