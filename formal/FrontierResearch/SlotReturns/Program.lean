import FrontierResearch.SlotReturns.Reset
import FrontierResearch.OpenProbe.Readout

/-! Compile expressions with a recursive parameter and an ordinary input. -/
namespace FrontierResearch.SlotReturns.Program
open T Factor Projection Slots SwapLabels Bohm Reset
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box boxCongr subBox fst snd fstBox sndBox)

abbrev Exp := Closed → Closed → Closed

def Code (f : Exp) :=
  ∃ M : T (Option Empty), ∀ Q X, Beta (sub (plug (box Q X)) M) (f Q X)

variable {f g : Exp}

theorem input : Code fun _ X => X :=
  ⟨snd (var none),fun Q X => sndBox Q X⟩

theorem self : Code fun Q _ => Q :=
  ⟨fst (var none),fun Q X => fstBox Q X⟩

theorem lit (K : Closed) : Code fun _ _ => K :=
  ⟨ren some K,fun _ _ => by rw [cancel]; exact .refl⟩

theorem apply (h : Code f) (k : Code g) : Code fun Q X => f Q X ·ₗ g Q X := by
  obtain ⟨M,h⟩ := h
  obtain ⟨N,k⟩ := k
  exact ⟨M ·ₗ N,fun _ _ => .app (h _ _) (k _ _)⟩

theorem pair (h : Code f) (k : Code g) : Code fun Q X => box (f Q X) (g Q X) := by
  obtain ⟨M,h⟩ := h
  obtain ⟨N,k⟩ := k
  exact ⟨box M N,fun _ _ => by rw [subBox]; exact boxCongr (h _ _) (k _ _)⟩

theorem tag (C : Closed) (h : Code f) (k : Code g) :
    Code fun Q X => label C (f Q X) (g Q X) :=
  apply (lit C) (pair h k)

theorem data (C : Closed) (h : Code f) (k : Code g) :
    Code fun Q X => out C (f Q X) (g Q X) :=
  apply (apply (lit (Slots.w ·ₗ Slots.w)) (tag C h k)) (tag C k h)

def feed (F : Closed) : Closed :=
  lam (lam (closedIn F ·ₗ box (var (some none)) (var none)))

theorem feedAt (F Q X : Closed) : Beta (feed F ·ₗ Q ·ₗ X) (F ·ₗ box Q X) := by
  apply Beta.trans (.app .root .refl)
  rw [sub,sub,closedSub,subBox,sub,sub]
  apply Beta.trans .root
  rw [sub,closedSub,closedSelf,subBox]
  change Beta (F ·ₗ box (sub (plug X) (ren some Q)) X) _
  rw [cancel]
  exact .refl

theorem tie (h : Code f) : ∃ Q, ∀ X, Beta (Q ·ₗ X) (f Q X) := by
  obtain ⟨M,g⟩ := h
  obtain v := OpenProbe.Readout.all (feed (lam M)) ident
  exact ⟨_,fun X => (Beta.app v.symm .refl).trans ((feedAt _ _ _).trans
    (Beta.root.trans (g _ _)))⟩

end FrontierResearch.SlotReturns.Program
