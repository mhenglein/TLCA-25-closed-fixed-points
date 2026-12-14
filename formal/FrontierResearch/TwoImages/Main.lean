import FrontierResearch.TwoImages.Kernel
import FrontierResearch.TwoImages.Mirror

/-! Exactly two common fixed classes, also the whole intersection of the
    images. Each map separately has infinitely many fixed classes. -/
namespace FrontierResearch.TwoImages.Main
open T Terms Kernel
open Injective (OneToOne)
open Projection (Exactly)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {p q x y f : Closed}

def F (p q : Closed) := lam (data (ren some (seed p q)) (ren some (A p q)) (var none))
def G (p q : Closed) := lam (data (ren some (seed p q)) (var none) (ren some (A p q)))

theorem left (p q x : Closed) :
    Beta (F p q ·ₗ x) (data (seed p q) (A p q) x) := by
  apply Beta.trans Beta.root
  rw [dataSub,cancel,cancel]
  exact .refl

theorem right (p q y : Closed) :
    Beta (G p q ·ₗ y) (data (seed p q) y (A p q)) := by
  apply Beta.trans Beta.root
  rw [dataSub,cancel,cancel]
  exact .refl

theorem fInj (p q : Closed) : OneToOne (F p q) :=
  fun _ _ h => sameLeft ((left _ _ _).symm.trans (h.trans (left _ _ _)))

theorem gInj (p q : Closed) : OneToOne (G p q) :=
  fun _ _ h => sameRight ((right _ _ _).symm.trans (h.trans (right _ _ _)))

theorem crossing (p q x y : Closed) : Beta (F p q ·ₗ x) (G p q ·ₗ y) ↔
    (Beta x (A p q) ∧ Beta y (A p q)) ∨ (Beta x (B p q) ∧ Beta y (B p q)) :=
  ⟨fun h => cross.mp ((left _ _ _).symm.trans (h.trans (right _ _ _))),
   fun h => (left _ _ _).trans ((cross.mpr h).trans (right _ _ _).symm)⟩

theorem fStates (p q x : Closed) : Fixed (F p q) (state p q x) :=
  (left _ _ _).trans (opens p q x).sound.symm

theorem fMany (pq : ¬ Beta p q) : Infinite (F p q) :=
  ⟨fun i => state p q (witness i),fun _ => fStates _ _ _,
    fun i j h => witnessDistinct i j (Separate.inject pq h)⟩

theorem gStates (p q x : Closed) : Fixed (G p q) (Mirror.mirror p q x) :=
  (right _ _ _).trans (Mirror.opensMirror p q x).sound.symm

theorem gMany (p q : Closed) : Infinite (G p q) := by
  obtain ⟨n,h⟩ := Mirror.cutoff p
  obtain ⟨m,k⟩ := Mirror.cutoff q
  refine ⟨fun i => Mirror.mirror p q (witness (n+m+i+1)),fun _ => gStates _ _ _,?_⟩
  intro i j t
  have d := witnessDistinct _ _ (Mirror.inject (h _ (by omega)) (k _ (by omega)) t)
  omega

def Anchors (p q x : Closed) := Beta x (A p q) ∨ Beta x (B p q)
def Shared (f g z : Closed) := ∃ x y, Beta z (f ·ₗ x) ∧ Beta z (g ·ₗ y)

theorem fixedCongr (h : Beta x y) (e : Fixed f y) : Fixed f x :=
  (Beta.app .refl h).trans (e.trans h.symm)

theorem fixes (d : Anchors p q x) : Fixed (F p q) x ∧ Fixed (G p q) x := by
  have h : Fixed (F p q) x :=
    d.elim (fun e => fixedCongr e (fStates p q p)) (fun e => fixedCongr e (fStates p q q))
  exact ⟨h,((crossing p q x x).mpr (d.imp (fun e => ⟨e,e⟩) (fun e => ⟨e,e⟩))).symm.trans h⟩

theorem shared (p q z : Closed) : Shared (F p q) (G p q) z ↔ Anchors p q z := by
  constructor
  · rintro ⟨x,y,l,r⟩
    have d := (crossing p q x y).mp (l.symm.trans r)
    have w : Anchors p q x := d.imp And.left And.left
    have e := l.trans (fixes w).1
    exact w.imp e.trans e.trans
  · intro h
    exact ⟨_,_,(fixes h).1.symm,(fixes h).2.symm⟩

theorem common (p q x : Closed) :
    Fixed (F p q) x ∧ Fixed (G p q) x ↔ Anchors p q x :=
  ⟨fun h => (shared p q x).mp ⟨_,_,h.1.symm,h.2.symm⟩,fixes⟩

theorem two (pq : ¬ Beta p q) {S : Closed → Prop}
    (spec : ∀ x, S x ↔ Anchors p q x) : Exactly S 2 := by
  refine ⟨fun i => if i.val = 0 then A p q else B p q,?_,?_⟩
  · intro i j h
    have d := Separate.anchors pq
    dsimp only at h
    split at h <;> split at h
    · omega
    · exact (d h).elim
    · exact (d h.symm).elim
    · omega
  · intro x
    rw [spec]
    constructor
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    rintro ⟨i,h⟩
    dsimp only at h
    split at h
    · exact .inl h
    exact .inr h

theorem counts (pq : ¬ Beta p q) :
    Exactly (Shared (F p q) (G p q)) 2 ∧
    Exactly (fun x => Fixed (F p q) x ∧ Fixed (G p q) x) 2 :=
  ⟨two pq (shared p q),two pq (common p q)⟩

theorem existsPair :
    ∃ f g : Closed, OneToOne f ∧ OneToOne g ∧ Infinite f ∧ Infinite g ∧
      Exactly (Shared f g) 2 ∧ Exactly (fun x => Fixed f x ∧ Fixed g x) 2 := by
  have ne : ¬ Beta (witness 0) (witness 1) :=
    fun h => Nat.zero_ne_one (witnessDistinct _ _ h)
  exact ⟨_,_,fInj _ _,gInj _ _,fMany ne,gMany _ _,counts ne⟩

end FrontierResearch.TwoImages.Main
