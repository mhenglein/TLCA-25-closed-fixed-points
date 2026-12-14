import FrontierResearch.TwoImages.Terms

/-! A direct smaller common reduct argument on the initial arguments.
    The reduction from a list endpoint must reach the *same* binder. -/
namespace FrontierResearch.TwoImages.Separate
open T Recurrence Terms
open LiteralReturn (separateBox leave)
open TwoClasses.Return (boxSmaller)
open TwoClasses.Gate (pendingSmaller mixed)
open PairedReturn.Read (boxRed)
open Injective (box)
open Shorten (Smaller)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {a b t u r s x y p q M N R : Closed}

theorem rightBox (l : Red (box a x) R) (h : Red (box b y) R) : Smaller x y R := by
  obtain ⟨_,_,rfl,_,i⟩ := boxRed l
  obtain ⟨_,_,e,_,j⟩ := boxRed h
  cases (separateBox e).2
  exact ⟨_,i,j,by simp only [box,nodes,nodesRen]; omega⟩

theorem earlier (h : Smaller x y M) (k : nodes M < nodes R) : Smaller x y R := by
  obtain ⟨_,l,r,t⟩ := h
  exact ⟨_,l,r,Nat.lt_trans t k⟩

/-- At a first edge, the tagged term either meets the opposite argument
    directly, or meets one of the two arms of the only printed link. -/
theorem stops (ne : x ≠ y)
    (l : Red (label (box a b) (box a x)) R)
    (h : Red (label (box a b) (box a y)) R) :
    Smaller x y R ∨ Smaller x b R ∨ Smaller a b R := by
  rw [literal] at l h
  have d : box a x ≠ box a y := fun e => ne (separateBox e).2
  obtain ⟨_,w,v,P,m,n,k⟩ := leave (Links.extract l h) d
  cases w with
  | start => exact (v rfl).elim
  | stop => exact .inl (earlier (rightBox m n) k)
  | first j =>
    obtain ⟨_,rfl,_⟩ := Shorten.binder m
    exact .inr (.inl (earlier (rightBox m (through (firstPath a b j) n)) k))
  | second j =>
    obtain ⟨_,rfl,_⟩ := Shorten.binder m
    exact .inr (.inr (earlier (boxSmaller m (through (secondPath a b j) n)) k))

theorem openBoth (ne : ¬ Beta x y) (l : Red (state p q x) R) (h : Red (state p q y) R) :
    Red (output p q x) R ∧ Red (output p q y) R := by
  rcases casesAt l with i|i <;> rcases casesAt h with j|j
  · obtain ⟨_,u,v,_⟩ := pendingSmaller i j
    exact (ne (u.sound.trans v.sound.symm)).elim
  · exact (mixed i j).elim
  · exact (mixed j i).elim
  · exact ⟨i,j⟩

theorem descend (ne : ¬ Beta x y) (l : Red (state p q x) R) (h : Red (state p q y) R) :
    Smaller (state p q x) (state p q y) R ∨
    Smaller (state p q x) (B p q) R ∨ Smaller (A p q) (B p q) R := by
  obtain ⟨m,n⟩ := openBoth ne l h
  obtain ⟨_,i,j,k⟩ := boxSmaller m n
  have d : state p q x ≠ state p q y := by
    intro e
    exact ne (by rw [(app.inj e).2]; exact .refl)
  rcases stops d i j with e|e|e
  · exact .inl (earlier e k)
  · exact .inr (.inl (earlier e k))
  · exact .inr (.inr (earlier e k))

theorem separate (pq : ¬ Beta p q) {x y R : Closed} (ne : ¬ Beta x y)
    (l : Red (state p q x) R) (h : Red (state p q y) R) : False := by
  have smaller {t u : Closed} (v : ¬ Beta t u)
      (e : Smaller (state p q t) (state p q u) R) : False := by
    obtain ⟨_,m,n,k⟩ := e
    exact separate pq v m n
  by_cases e : Beta x q
  · have v : ¬ Beta y q := fun f => ne (e.trans f.symm)
    have d : ¬ Beta y x := fun f => ne f.symm
    exact (descend d h l).elim (smaller d) (fun a => a.elim (smaller v) (smaller pq))
  exact (descend ne l h).elim (smaller ne) (fun a => a.elim (smaller e) (smaller pq))
termination_by nodes R

theorem inject (pq : ¬ Beta p q) (e : Beta (state p q x) (state p q y)) : Beta x y := by
  obtain ⟨_,l,h⟩ := churchRosser.mp e
  exact Classical.byContradiction fun n => separate pq n l h

theorem anchors (pq : ¬ Beta p q) : ¬ Beta (A p q) (B p q) :=
  fun e => pq (inject pq e)

end FrontierResearch.TwoImages.Separate
