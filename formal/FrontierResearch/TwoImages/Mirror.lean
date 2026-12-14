import FrontierResearch.TwoImages.Separate

/-! Infinitely many fixed points for the other injection. -/
namespace FrontierResearch.TwoImages.Mirror
open T Recurrence Terms
open LiteralReturn (separateBox leave)
open TwoClasses.Return (boxSmaller)
open TwoClasses.Gate (Pending pendingSmaller mixed)
open Injective (box)
open Shorten (Smaller)
open Separate (earlier)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {p q a b x y v t u R : Closed} {α : Type}

def bodyAt (t a w : T α) : T α :=
  lam (data (ren some t) (ren some w ·ₗ var none) (ren some a))
def half (t a : Closed) :=
  lam (bodyAt (ren some t) (ren some a) (var none ·ₗ var none))
def rootAt (t a : Closed) := half t a ·ₗ half t a
def mirror (p q x : Closed) := rootAt (seed p q) (A p q) ·ₗ x
def view (p q x : Closed) := data (seed p q) (mirror p q x) (A p q)

theorem first (t a : Closed) :
    WeakHead.Head (rootAt t a) (bodyAt t a (rootAt t a)) := by
  apply Stages.fire
  simp only [bodyAt,sub,dataSub,BohmSeed.shift,cancel]
  rfl

theorem second (p q x : Closed) :
    WeakHead.Head (bodyAt (seed p q) (A p q) (rootAt (seed p q) (A p q)) ·ₗ x)
      (view p q x) := by
  apply Stages.fire
  rw [dataSub,cancel,sub,cancel,cancel]
  rfl

theorem opensMirror (p q x : Closed) : Red (mirror p q x) (view p q x) :=
  .step (WeakHead.Head.left (x := x) (first _ _)).par (.step (second p q x).par .refl)

theorem casesMirror (h : Red (mirror p q x) R) :
    Pending x R ∨ Red (view p q x) R := by
  rcases Shorten.expose (.left (first _ _)) h with w|w
  · exact .inl (TwoClasses.Gate.pending w)
  exact (Shorten.expose (second p q x) w).imp TwoClasses.Gate.pending id

theorem stops (ne : x ≠ y)
    (l : Red (label (box a b) (box x a)) R)
    (h : Red (label (box a b) (box y v)) R) :
    Smaller x y R ∨ Smaller x a R ∨ Smaller x b R := by
  rw [literal] at l h
  have d : box x a ≠ box y v := fun e => ne (separateBox e).1
  obtain ⟨_,w,v,P,m,n,k⟩ := leave (Links.extract l h) d
  cases w with
  | start => exact (v rfl).elim
  | stop => exact .inl (earlier (boxSmaller m n) k)
  | first j =>
    obtain ⟨_,rfl,_⟩ := Shorten.binder m
    exact .inr (.inl (earlier (boxSmaller m (through (firstPath a b j) n)) k))
  | second j =>
    obtain ⟨_,rfl,_⟩ := Shorten.binder m
    exact .inr (.inr (earlier (boxSmaller m (through (secondPath a b j) n)) k))

/-- A comparison against a different mirror or one of the two anchors. -/
def Against (p q x u : Closed) :=
  (∃ y, ¬ Beta x y ∧ u = mirror p q y) ∨ u = A p q ∨ u = B p q

theorem unequal (xp : ¬ Beta x p) (xq : ¬ Beta x q) (d : Against p q x u) :
    mirror p q x ≠ u := by
  rintro rfl
  rcases d with ⟨y,ne,e⟩|e|e
  · exact ne (by rw [(app.inj e).2]; exact .refl)
  · exact xp (by rw [(app.inj e).2]; exact .refl)
  exact xq (by rw [(app.inj e).2]; exact .refl)

theorem alternatives (xp : ¬ Beta x p) (xq : ¬ Beta x q) (d : Against p q x u)
    (r : Red u R) :
    (∃ t, ¬ Beta x t ∧ Pending t R) ∨
      ∃ y v, Against p q x y ∧ Red (data (seed p q) y v) R := by
  rcases d with ⟨t,ne,rfl⟩|rfl|rfl
  · rcases casesMirror r with e|e
    · exact .inl ⟨_,ne,e⟩
    exact .inr ⟨_,_,.inl ⟨_,ne,rfl⟩,e⟩
  · rcases casesAt r with e|e
    · exact .inl ⟨_,xp,e⟩
    exact .inr ⟨_,_,.inr (.inl rfl),e⟩
  rcases casesAt r with e|e
  · exact .inl ⟨_,xq,e⟩
  exact .inr ⟨_,_,.inr (.inl rfl),e⟩

theorem avoid (xp : ¬ Beta x p) (xq : ¬ Beta x q) {u R : Closed} (d : Against p q x u)
    (l : Red (mirror p q x) R) (h : Red u R) : False := by
  rcases casesMirror l with i|i <;>
    rcases alternatives xp xq d h with ⟨_,ne,j⟩|⟨y,v,g,j⟩
  · obtain ⟨_,m,n,_⟩ := pendingSmaller i j
    exact ne (m.sound.trans n.sound.symm)
  · exact mixed i j
  · exact mixed j i
  obtain ⟨_,m,n,k⟩ := boxSmaller i j
  have smaller {z : Closed} (e : Against p q x z) (a : Smaller (mirror p q x) z R) : False := by
    obtain ⟨_,s,t,r⟩ := a
    exact avoid xp xq e s t
  rcases stops (unequal xp xq g) m n with w|w|w
  · exact smaller g (earlier w k)
  · exact smaller (.inr (.inl rfl)) (earlier w k)
  exact smaller (.inr (.inr rfl)) (earlier w k)
termination_by nodes R

theorem inject (xp : ¬ Beta x p) (xq : ¬ Beta x q)
    (h : Beta (mirror p q x) (mirror p q y)) : Beta x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact Classical.byContradiction fun ne => avoid xp xq (.inl ⟨_,ne,rfl⟩) l r

theorem cutoff (p : Closed) : ∃ n, ∀ i, n < i → ¬ Beta (witness i) p := by
  by_cases h : ∃ j, Beta (witness j) p
  · obtain ⟨j,e⟩ := h
    refine ⟨j,fun i k t => ?_⟩
    exact (Nat.ne_of_lt k) (witnessDistinct _ _ (e.trans t.symm))
  exact ⟨0,fun i _ t => h ⟨i,t⟩⟩

end FrontierResearch.TwoImages.Mirror
