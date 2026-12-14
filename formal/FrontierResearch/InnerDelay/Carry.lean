import FrontierResearch.Directed.Project

/-! Track one arbitrary open argument of a stage, including stops under
the pending binder. All subsequent ordinary stages use their usual syntax. -/
namespace FrontierResearch.InnerDelay.Carry
open T Stages Directed Directed.Budget
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {k i : Nat} {P R S V U Z : Body} {M N : Closed}

def front (c : Data) (k : Nat) (P R : Body) := fAt c k ·ₗ P ·ₗ R

def cell (c : Data) (k : Nat) (P : Body) := front c k P (gAt c k)

def pending (c : Data) (k : Nat) (P : Body) :=
  w (op c k (entry c k)) ·ₗ (w (cell c (k+1) P) ·ₗ var none)

theorem put (c : Data) (k : Nat) (P R : Body) :
    sub (plug R) (pending c k P) =
      stage c k (entry c k) (cell c (k+1) P ·ₗ R) := by
  simp only [pending,stage,w,sub,plug,cancel]

theorem opened (c : Data) (k : Nat) (P : Body) :
    ren closeName (pending c k P) =
      stage c k (entry c k) (cell c (k+1) P ·ₗ a) := by
  simp only [pending,stage,ren,closeW]
  rfl

theorem reach (c : Data) (k : Nat) (P : Body) :
    WeakHead.Path (fAt c k ·ₗ P) (lam (pending c k P)) := by
  have e := (left (pathF (fstAux c) (G c)) (w (index c k))).trans
    (pathA a (w c.e) (w c.s) (F c) (G c) (w (index c k)))
  refine (left e P).trans (.step (fire ?_) .refl)
  simp only [w,sub,BohmSeed.shift,plug,up,cancel]
  rfl

/-- After consumption the open argument occurs in an item in the tail.
Ordinary items can later be prepended to that item. -/
inductive Marked (c : Data) (P : Body) (k : Nat) : Body → Prop where
  | first {R : Body} : Marked c P k (cell c (k+1) P ·ₗ R)
  | later {R : Body} {M : Closed} :
      Marked c P k R → Marked c P k (item c (k+1) M ·ₗ R)

theorem carried (t : Travel c k M R N S) (h : Marked c P k R) :
    Marked c P k S := by
  induction t with
  | refl => exact h
  | more _ ih => exact ih (.later h)

inductive Position (c : Data) (P : Body) (k i : Nat) : Body → Body → Prop where
  | direct {v u t : Body} :
      Rounds i P u → Position c P k i (v ·ₗ u) t
  | wait {b : T (Option (Option Empty))} {t : Body} :
      Rounds i (stage c k (entry c k) (cell c (k+1) P ·ₗ a)) (ren closeName b) →
      Position c P k i (lam b) t
  | tail {R v t : Body} :
      Marked c P k R → Rounds i R t → Position c P k i v t

theorem ordinary (m : Marked c P k R) (r : Rounds i (stage c k M R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Position c P k i v t := by
  obtain ⟨_,_,_,_,tr,rfl,_,b⟩ := Project.stopBudget r
  exact ⟨_,_,rfl,.tail (carried tr m) b⟩

theorem locate (r : Rounds i (front c k P R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Position c P k i v t := by
  obtain ⟨_,p,q⟩ := Budget.factor r
  obtain ⟨_,d⟩ := Stages.count p
  rcases cut (reach c k P) d with ⟨u,rfl,h,t⟩ | ⟨j,_,f⟩
  · have e := (left (pathF (fstAux c) (G c)) (w (index c k))).trans
      (pathA a (w c.e) (w c.s) (F c) (G c) (w (index c k)))
    rcases cut e h with ⟨v,rfl,_⟩ | ⟨_,_,g⟩
    · obtain ⟨_,_,rfl,l,_⟩ := innerApp q
      obtain ⟨_,_,rfl,_,z⟩ := innerApp l
      exact ⟨_,_,rfl,.direct z⟩
    · have w1 := stop g
      rw [w1] at t
      have eq := w1.trans (already t)
      rw [eq] at q
      obtain ⟨_,_,rfl,l,_⟩ := innerApp q
      obtain ⟨_,rfl,z⟩ := innerLam l
      refine ⟨_,_,rfl,.wait ?_⟩
      rw [←opened]
      exact Budget.map (ren closeName) (fun d => d.rename closeName) z
  · rw [put] at f
    obtain ⟨_,_,tr,s⟩ := stopped f
    rcases s with ⟨v,rfl⟩ | rfl
    · obtain ⟨_,_,rfl,_,z⟩ := innerApp q
      exact ⟨_,_,rfl,.tail (carried tr .first) z⟩
    · obtain ⟨_,_,rfl,_,z⟩ := innerApp q
      exact ⟨_,_,rfl,.tail (carried tr .first) z⟩

theorem never {b : T (Option (Option Empty))} (d : Red (cell c k P) (lam b)) :
    False := by
  obtain ⟨_,r⟩ := Budget.count d
  obtain ⟨_,_,e,_⟩ := locate r
  cases e

end FrontierResearch.InnerDelay.Carry
