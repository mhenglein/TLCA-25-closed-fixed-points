import FrontierResearch.JointImages.Rows
import FrontierResearch.AxisWeight.Guard
import FrontierResearch.Contexts

/-! Two limits on passing from the joint problem to one map. -/
namespace FrontierResearch.JointImages.Limits
open T Main Rows Factor
open Injective (box fst boxCongr subBox fstBox project OneToOne)
open DeedBox.Missed (Listed listClosed listSearch)
open AxisWeight.Guard (outside noReader)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {t a b x y k : Closed}

def graph (t a b : Closed) := [box (t ·ₗ a) a,box (t ·ₗ b) b]

theorem singleton (n : ¬ Beta (t ·ₗ a) (t ·ₗ b)) (k x : Closed) :
    Code k (fun v => Listed (graph t a b) (box (fst (box (t ·ₗ a) k)) v)) x ↔
    Beta x (box a k) := by
  constructor
  · rintro ⟨v,⟨w,h,e⟩,f⟩
    simp only [graph,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact f.trans (boxCongr (project e).2 .refl)
    exact (n ((fstBox _ _).symm.trans (project e).1)).elim
  exact fun e => ⟨a,⟨box (t ·ₗ a) a,by simp [graph],boxCongr (fstBox _ _) .refl⟩,e⟩

theorem flip (t a b : Closed) : Listed (graph t a b) = Listed (graph t b a) := by
  funext x
  simp [Listed,graph,or_comm]

def reader (D k : Closed) := lam (fst (ren some D ·ₗ box (var none) (ren some k)))

theorem read {D z : Closed} (e : Beta (D ·ₗ box z k) (box a k)) :
    Beta (reader D k ·ₗ z) a := by
  apply Beta.trans Beta.root
  simp only [fst,sub,subBox,cancel]
  exact (Beta.app e .refl).trans (fstBox _ _)

/-- Even at two parameters with unique joint answers there need
    not be a single closed operation selecting those answers. -/
theorem noChoice (d : ¬ Beta a b) :
    ∃ f Q k u v : Closed, OneToOne f ∧ Infinite f ∧
      (∀ y : Closed, OneToOne (Q ·ₗ y) ∧ Infinite (Q ·ₗ y)) ∧
      (∀ x, Fixed f x ∧ Fixed (Q ·ₗ u) x ↔ Beta x (box a k)) ∧
      (∀ x, Fixed f x ∧ Fixed (Q ·ₗ v) x ↔ Beta x (box b k)) ∧
      ¬ ∃ D : Closed, Beta (D ·ₗ u) (box a k) ∧ Beta (D ·ₗ v) (box b k) := by
  obtain ⟨t,h,_⟩ := outside d ident
  have n : ¬ Beta (t ·ₗ a) (t ·ₗ b) := fun e => d (AxisWeight.Guard.app h.1 e)
  obtain ⟨f,k,i,m,g⟩ := uniformRows
  obtain ⟨Q,r⟩ := g _ (listSearch (graph t a b)) (listClosed _)
  refine ⟨f,Q,k,box (t ·ₗ a) k,box (t ·ₗ b) k,i,m,fun y => ⟨(r y).1,(r y).2.1⟩,
    fun x => ((r _).2.2 x).trans (singleton n k x),?_,?_⟩
  · intro x
    apply ((r _).2.2 x).trans
    rw [flip]
    exact singleton (fun e => n e.symm) k x
  rintro ⟨D,l,w⟩
  exact noReader h _ (read l) (read w)

def decode (D : Closed) := lam (fst (ren some D ·ₗ var none))

theorem observe {D z : Closed} (e : Beta (D ·ₗ z) (box a k)) :
    Beta (decode D ·ₗ z) a := by
  apply Beta.trans Beta.root
  simp only [fst,sub,cancel]
  exact (Beta.app e .refl).trans (fstBox _ _)

/-- These two codes are the entire joint answer. If they can even be
    read off two fixed points of a single operator, it has infinitely many. -/
theorem noFiniteDecoder :
    ∃ f g k : Closed, let A := box omegaTerm k
                      let B := box (omegaTerm ·ₗ omegaTerm) k
                      ¬ Beta A B ∧ OneToOne f ∧ OneToOne g ∧ Infinite f ∧ Infinite g ∧
                      (∀ x, Fixed f x ∧ Fixed g x ↔ Beta x A ∨ Beta x B) ∧
                      ∀ H D x y : Closed, Fixed H x → Fixed H y →
                        Beta (D ·ₗ x) A → Beta (D ·ₗ y) B → Infinite H := by
  have d := Bohm.sameViewsNotBeta.2.2.2
  obtain ⟨f,Q,k,n,i,m,h,r,_⟩ := simultaneous d
  let A := box omegaTerm k
  refine ⟨f,Q ·ₗ A,k,n,i,(h _).1,m,(h _).2,r,?_⟩
  intro H D x y l w e t
  have a := observe e
  have b := observe t
  have s : Contexts.Separates H (decode D) :=
    ⟨x,y,l,w,fun v => d (a.symm.trans (v.trans b))⟩
  apply Contexts.recurrentImage s l a
  intro u p
  rw [Bohm.omegaRigid.eq p]
  exact .refl

end FrontierResearch.JointImages.Limits
