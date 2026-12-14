import FrontierResearch.SlotEvaluation.Split

/-! On all closed slots the same case holds. A function sending one
slot to a slot has a slot fixed point. Under finite count it agrees on all
slots with a function landing in slots everywhere. -/
namespace FrontierResearch.SlotEvaluation.Action
open T Factor BohmSeed Bohm Recurrence Probes Slots Split
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {D : Closed}

def Acts (D : Closed) (r : Closed → Closed → Closed) :=
  ∀ a b, Beta (D ·ₗ enc a b) (r a b)

def output (U V a b : Closed) := enc (U ·ₗ enc a b) (V ·ₗ enc a b)
def opposite (a b : Closed) := enc b a
def Slot (X : Closed) := ∃ a b, Beta X (enc a b)

theorem casesAt (h : Slot (D ·ₗ enc X Y)) :
    Acts D enc ∨ Acts D opposite ∨ ∃ U V, Acts D (output U V) := by
  obtain ⟨u,v,h⟩ := h
  have j := atOne h (var false) (var true)
  rcases j with e|e|⟨U,V,e⟩
  · left
    intro a b
    have w := instantiate e (fill a b)
    rw [sub,closedSub,closedSelf] at w; exact w
  · right; left
    intro a b
    have w := instantiate e (fill a b)
    rw [sub,closedSub,closedSelf] at w; exact w
  right; right; refine ⟨U,V,?_⟩
  intro a b
  have w := instantiate e (fill a b)
  simp only [sub,closedSub,closedSelf,encSub] at w; exact w

theorem many (h : ∀ a : Closed, Fixed D (enc a a)) : Infinite D := by
  refine ⟨fun i => enc (witness i) (witness i),fun _ => h _,?_⟩
  exact fun i j e => Classical.byContradiction fun d => SwapLabels.witnessNe d (Slots.recover e).1

def total (U V : Closed) : Closed :=
  lam (enc (ren some U ·ₗ var none) (ren some V ·ₗ var none))

theorem compute (U V X : Closed) :
    Beta (total U V ·ₗ X) (enc (U ·ₗ X) (V ·ₗ X)) := by
  apply Beta.trans .root
  simp only [encSub,sub,cancel]; exact .refl

theorem reduction (v : Acts D (output U V)) (X : Closed) :
    Fixed (total U V) X ↔ Fixed D X ∧ Slot X := by
  have d (x y : Closed) := (compute U V (enc x y)).trans (v x y).symm
  have e (h : Slot X) : Beta (total U V ·ₗ X) (D ·ₗ X) := by
    obtain ⟨a,b,w⟩ := h
    exact (Beta.app .refl w).trans ((d _ _).trans (.app .refl w.symm))
  constructor
  · intro h
    have g : Slot X := ⟨_,_,h.symm.trans (compute _ _ _)⟩
    exact ⟨(e g).symm.trans h,g⟩
  exact fun ⟨f,g⟩ => (e g).trans f

theorem finite (h : Slot (D ·ₗ enc X Y)) (d : ¬ Infinite D) :
    ∃ U V, ∀ Z, Fixed (total U V) Z ↔ Fixed D Z ∧ Slot Z := by
  rcases casesAt h with c|c|⟨_,_,a⟩
  · exact (d (many (fun w => c w w))).elim
  · exact (d (many (fun w => c w w))).elim
  exact ⟨_,_,reduction a⟩

theorem fixed (h : Slot (D ·ₗ enc X Y)) : ∃ Z, Fixed D Z ∧ Slot Z := by
  rcases casesAt h with c|c|⟨_,_,a⟩
  · exact ⟨_,c X X,_,_,.refl⟩
  · exact ⟨_,c X X,_,_,.refl⟩
  exact ⟨_,(reduction a _).mp (pointFixed _)⟩


end FrontierResearch.SlotEvaluation.Action
