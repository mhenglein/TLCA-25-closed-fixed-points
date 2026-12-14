import FrontierResearch.CongruenceFeedback.Partition
import FrontierResearch.SlotReturns.Program

/-! Feed the final classifier to its own kernel rule by an extra Church-pair coordinate. -/
namespace FrontierResearch.CongruenceFeedback.Diagonal
open T Data D Histories RawChange.Ground RepresentedActions Partition TestPair
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box fst snd fstBox sndBox)
abbrev Rule := Closed → Rel

def Stable (P : Rule) :=
  ∀ {A B a b x y}, Beta A B → Beta a x → Beta b y → P A a b → P B x y

def Searchable (P : Rule) :=
  ∀ {j x y : Expr}, Code j → Code x → Code y →
    Find fun a b => P (j a b) (x a b) (y a b)

def lifted (P : Rule) (a b : Closed) :=
  Beta (fst a) (fst b) ∧ P (fst a) (snd a) (snd b)

variable {P : Rule}

theorem stable (t : Stable P) : Printer.Stable (lifted P) := by
  intro a b x y e f h
  exact ⟨(Beta.app e.symm .refl).trans (h.1.trans (.app f .refl)),
    t (.app e .refl) (.app e .refl) (.app f .refl) h.2⟩

theorem check (s : Searchable P) : Find (lifted P) :=
  both (TestPair.eq (app first (lit _)) (app second (lit _)))
    (s (app first (lit _)) (app first (lit _)) (app second (lit _)))

def Fiber (J : Closed) (g : Rel) (a b : Closed) :=
  Beta (fst a) (fst b) ∧ (Beta (fst a) J → g (snd a) (snd b))

theorem keep {g : Rel} (k : Partition.Equiv g) (J : Closed) : Partition.Equiv (Fiber J g) := by
  constructor
  · exact fun h => ⟨.app h .refl,fun _ => k.base (.app h .refl)⟩
  · exact fun h => ⟨h.1.symm,fun e => k.flip (h.2 (h.1.trans e))⟩
  · exact fun h t => ⟨h.1.trans t.1,fun e => k.chain (h.2 e) (t.2 (h.1.symm.trans e))⟩

theorem construct (s : Searchable P) (t : Stable P) : ∃ J, Minimal (P J) J := by
  obtain ⟨M,v,u⟩ := standard (check s) (stable t)
  have d : SlotReturns.Program.Code (fun J x => M ·ₗ box J x) :=
    SlotReturns.Program.apply (SlotReturns.Program.lit _)
      (SlotReturns.Program.pair SlotReturns.Program.self SlotReturns.Program.input)
  obtain ⟨J,e⟩ := SlotReturns.Program.tie d
  refine ⟨J,?_,?_⟩
  · intro x y h
    have w : lifted P (box J x) (box J y) :=
      ⟨(fstBox _ _).trans (fstBox _ _).symm,
        t (fstBox _ _).symm (sndBox _ _).symm (sndBox _ _).symm h⟩
    exact (e x).trans ((v _ _ w).trans (e y).symm)
  intro g k p x y h
  have w : Kernel M (box J x) (box J y) := (e x).symm.trans (h.trans (e y))
  have f := u (Fiber J g) (keep k J)
    (fun _ _ z => ⟨z.1,fun a => p _ _ (t a .refl .refl z.2)⟩) _ _ w
  exact transport k (f.2 (fstBox _ _)) (sndBox _ _) (sndBox _ _)

end FrontierResearch.CongruenceFeedback.Diagonal
