import FrontierResearch.CongruenceFeedback.Alarm

/-! For any prescribed searchable links depending on the classifier, a contractive realizer has exactly the required kernel. -/
namespace FrontierResearch.CongruenceFeedback.Kernel
open T RawChange.Ground Partition Diagonal _root_.FrontierResearch.CongruenceFeedback.Guard
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {P : Rule} {g : Rel}

theorem existence (s : Searchable P) (t : Stable P) :
    ∃ J, Minimal (P J) J ∧ Contractive J := by
  let Q : Rule := fun J a b => P J a b ∨ Fires J a b
  have k : Searchable Q := fun j a b => Alarm.union (s j a b) (Alarm.search j a b)
  have l : Stable Q := fun e m n h => h.imp (t e m n) (Guard.stable e m n)
  obtain ⟨J,d,u⟩ := construct k l
  have p := force (F := J) (fun a b h => d a b (.inr h))
  exact ⟨J,⟨fun a b v => d a b (.inl v),
    fun g b w => u g b (fun x y h => h.elim (w x y) (fun v => b.base (harmless p v)))⟩,p⟩

theorem given (s : RepresentedActions.TestPair.Find g) (t : Partition.Equiv g) :
    ∃ J, (∀ x y, Partition.Kernel J x y ↔ g x y) ∧ Contractive J := by
  have p : Searchable (fun _ => g) := by
    intro j a b _ h k
    obtain ⟨f,c,u⟩ := s
    obtain ⟨l,m,v⟩ := h
    obtain ⟨r,n,w⟩ := k
    refine ⟨fun d t => f (Data.D.p (l d) (r d)) t,
      c.two (.pair (m.after (.left .input)) (n.after (.left .input))) (.right .input),?_⟩
    intro x y
    dsimp only
    rw [v,w]
    exact u _ _
  obtain ⟨J,⟨l,r⟩,q⟩ := existence p (fun _ a b h => transport t h a b)
  exact ⟨J,fun x y => ⟨r g t (fun _ _ => id) x y,l x y⟩,q⟩

theorem fromTheory (s : RepresentedActions.TestPair.Find g) (t : Theory g) :
    ∃ J, (∀ x y, Partition.Kernel J x y ↔ g x y) ∧ Contractive J :=
  given s ⟨t.base,t.flip,t.chain⟩

end FrontierResearch.CongruenceFeedback.Kernel
