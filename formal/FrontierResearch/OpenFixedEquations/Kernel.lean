import FrontierResearch.OpenFixedEquations.Uniform

/-! An equation between different keys is possible exactly when both
observations become the same closed constant after finite iteration. -/
namespace FrontierResearch.OpenFixedEquations.Kernel
open T Factor BohmSeed Bohm Recurrence Probes Engine Parse FiniteSections.Live OpenFixedEquations.Choices Compact
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it itSub)
open FiniteSections.Tag (cong changed needs)
variable {p q : Key} {c d : T Unit} {a : T A}

def Settles (F : Closed) (c : T Unit) (W : Closed) :=
  ∃ k, Beta (useAt c (it (closedIn F) k (var ()))) (closedIn W)

def traceAt (p : Key) (c : T Unit) := useAt c (solve p (var ()))

theorem iter (h : Beta (closedIn F ·ₗ a) a) (k : Nat) :
    Beta (it (closedIn F) k a) a := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (Beta.app .refl ih).trans h

theorem constant (h : Settles F c W) (x : T A) (f : Beta (closedIn F ·ₗ x) x) :
    Beta (useAt c x) (closedIn W) := by
  obtain ⟨n,u⟩ := h
  have g := Slots.instantiate u (fun _ => x)
  rw [changed,itSub,closedSub,closedSub] at g
  exact (cong _ (iter f n)).symm.trans g

theorem value (u : Implements p F) (h : Settles F c W) :
    Beta (traceAt p c) (closedIn W) :=
  constant h _ ((u _).symm.trans (fixes _ _))

theorem forced (h : Beta (useAt c (FiniteSections.Tag.call F (var ()))) (closedIn W)) :
    Settles F c W := by
  have d : ¬ Live F c := fun e => needs e W h
  unfold Live at d
  obtain ⟨n,f⟩ := Classical.not_forall.mp d
  obtain ⟨V,f⟩ := Classical.not_forall.mp f
  have v : Settles F c V := ⟨n,Classical.byContradiction f⟩
  have t := value (compiledWorks F) v
  rw [traceAt,original] at t
  exact ⟨n,(Classical.byContradiction f).trans (t.symm.trans h)⟩

theorem reads (e : Reading) (p : Key) (c : T Unit) :
    Read e () (traceAt p c) (useAt c (out p (mark e p p (var ())))) :=
  Parse.lift _ (fun _ => solver _ _ _)

theorem independent (r : ¬ Related q p) (h : Beta (traceAt p c) (traceAt q d))
    (x : T A) (f : Generic.Solution p x) :
    Beta (useAt c x) (useAt d (closedIn (point (op q)))) := by
  have v := focusValid f
  have z := Replay.reflect (reads (focus p) p c) (reads (focus p) q d) h (fun _ => x) v
  simp only [changed,outSub,markSub,sub] at z
  have t := Generic.interpret q v
  rw [there r] at t
  exact (cong _ (Generic.atFocus f)).symm.trans (z.trans (cong _ t))

theorem threshold (u : Implements p F) (r : ¬ Related q p)
    (h : Beta (traceAt p c) (traceAt q d)) : ∃ W, Settles F c W := by
  let x : T Unit := solve (compiled F) (var ())
  have f := (u x).trans (((compiledWorks F) x).symm.trans (fixes _ _))
  have g := independent r h x f
  unfold x at g
  rw [original] at g
  refine ⟨useAt d (point (op q)),forced ?_⟩
  rw [closedIn,renAsSub,changed,← renAsSub]
  exact g

theorem crossing (u : Implements p F) (v : Implements q G) (r : ¬ Related q p) :
    Beta (traceAt p c) (traceAt q d) ↔ ∃ W, Settles F c W ∧ Settles G d W := by
  constructor
  · intro h
    obtain ⟨W,a⟩ := threshold u r h
    obtain ⟨V,b⟩ := threshold v (fun t => r ⟨t.1.symm,t.2.symm⟩) h.symm
    obtain ⟨n,w⟩ := b
    exact ⟨W,a,n,w.trans ((value v ⟨n,w⟩).symm.trans (h.symm.trans (value u a)))⟩
  rintro ⟨W,a,b⟩
  exact (value u a).trans (value v b).symm


def Common (F G : Closed) :=
  ∃ W, Settles F (var ()) W ∧ Settles G (var ()) W

theorem pickerEq :
    Beta (picker p) (picker q) ↔ Beta (solve p (var ())) (solve q (var ())) := by
  constructor
  · intro e
    exact (applyPicker _ _).symm.trans
      ((Beta.app (weaken e Empty.elim) .refl).trans (applyPicker _ _))
  intro e
  have h := Slots.instantiate e (fun _ => var (none : Option Empty))
  rw [solveSub,solveSub] at h
  exact .lam h

theorem equal (u : Implements p F) (v : Implements q G) :
    Beta (picker p) (picker q) ↔ Related p q ∨ Common F G := by
  by_cases r : Related p q
  · exact ⟨fun _ => .inl r,fun _ => Uniform.congr r⟩
  rw [or_iff_right r,pickerEq]
  exact crossing (c := var ()) (d := var ()) u v (fun h => r ⟨h.1.symm,h.2.symm⟩)

theorem classify (F G : Closed) :
    Beta (Uniform.classifier ·ₗ F) (Uniform.classifier ·ₗ G) ↔ Beta F G ∨ Common F G := by
  have h := equal (directWorks F) (directWorks G)
  constructor
  · intro w
    exact (h.mp ((Uniform.classEq F).symm.trans (w.trans (Uniform.classEq G)))).imp
      And.right id
  intro w
  exact (Uniform.classEq F).trans ((h.mpr (w.imp (fun j => ⟨.refl,j⟩) id)).trans
    (Uniform.classEq G).symm)

end FrontierResearch.OpenFixedEquations.Kernel
