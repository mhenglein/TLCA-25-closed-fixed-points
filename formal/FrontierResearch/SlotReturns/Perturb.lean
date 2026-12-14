import FrontierResearch.SlotReturns.Fiber

/-! Test one fibre of a retraction by perturbing the diagonal argument. -/
namespace FrontierResearch.SlotReturns.Perturb
open T Factor Projection Slots SwapLabels Program Fiber Units
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Reset (anchor)
variable {M t d p a b : Closed} {J : Closed → Closed}

def Maps (J : Closed → Closed) :=
  ∀ f : Exp, Code f → Code fun Q Y => J (f Q Y)

def AllUnits (C : Closed) := ∀ d, InRange C d → ∃ M, UnitAt C M d

def errorAt (C R t X : Closed) := out C (t ·ₗ X) (t ·ₗ (R ·ₗ X))

variable {h f g : Closed → Closed}

theorem respects (j : Maps h) (e : Beta X Y) : Beta (h X) (h Y) := by
  obtain ⟨M,u⟩ := j _ input
  have v (Z) : Beta (feed (lam M) ·ₗ ident ·ₗ Z) (h Z) :=
    (feedAt _ _ _).trans (Beta.root.trans (u _ _))
  exact (v _).symm.trans ((Beta.app .refl e).trans (v _))

def shift (C R M : Closed) (J f g : Closed → Closed) (t X : Closed) :=
  M ·ₗ (R ·ₗ X) ·ₗ J (out C (t ·ₗ f X) (t ·ₗ g X))

theorem variation (r : Realizes n C) (d : Retracts C R) (u : UnitAt C M p)
    (y : Maps f) (z : Maps g) (e : ∀ Y, InRange C Y → Beta (f Y) (g Y))
    (j : Maps J) (b : ∀ Y, InRange C Y → InRange C (J Y))
    (a : Beta (J (anchor C)) p) (s : Quiet C X) (t : Closed) :
    Beta (shift C R M J f g t X) (R ·ₗ X) := by
  have c : Code (shift C R M J f g) :=
    Program.apply (Program.apply (lit M) (Program.apply (lit R) input))
      (j _ (data C (Program.apply self (y _ input)) (Program.apply self (z _ input))))
  have reset (t Y) (e : Beta (t ·ₗ f Y) (t ·ₗ g Y)) :
      Beta (shift C R M J f g t Y) (R ·ₗ Y) := by
    exact neutral u (d.1 _) ((respects j ((Reset.test r).mpr e)).trans a)
  have m (t Y) : InRange C (shift C R M J f g t Y) :=
    u.1 _ _ (d.1 _) (b _ (onRange _ _ _))
  have k (t Y) (p : InRange C Y) : Beta (shift C R M J f g t Y) Y :=
    (reset _ _ (.app .refl (e Y p))).trans (d.2 _ p)
  exact (invariant s c m k t (const ident)).trans
    (reset _ _ ((constApply _ _).trans (constApply _ _).symm))

theorem agreement (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (y : Maps f) (z : Maps g) (e : ∀ Y, InRange C Y → Beta (f Y) (g Y))
    (j : Maps J) (b : ∀ Y, InRange C Y → InRange C (J Y))
    (a : Beta (J (anchor C)) (R ·ₗ X)) (s : Quiet C X) :
    Beta (J (out C (f X) (g X))) (R ·ₗ X) := by
  obtain ⟨M,v⟩ := u _ (d.1 X)
  have h := variation r d v y z e j b a s ident
  exact (respects j (Reset.cong C (identFixed _).symm (identFixed _).symm)).trans
    ((v.2.2 _ (b _ (onRange _ _ _))).symm.trans h)

theorem forced (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (j : Maps J) (b : ∀ Y, InRange C Y → InRange C (J Y))
    (a : Beta (J (anchor C)) (R ·ₗ X)) (s : Quiet C X) (t : Closed) :
    Beta (J (errorAt C R t X)) (R ·ₗ X) :=
  agreement (f := fun Y => t ·ₗ Y) (g := fun Y => t ·ₗ (R ·ₗ Y)) r d u
    (fun _ v => Program.apply (lit _) v)
    (fun _ v => Program.apply (lit _) (Program.apply (lit _) v))
    (fun _ p => .app .refl (d.2 _ p).symm) j b a s

theorem firstRaw (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (h : Beta (R ·ₗ X) (out C a b)) (s : Quiet C X) (t : Closed)
    (j : Maps J) (e : Beta (J (anchor C)) a) : Beta (J (errorAt C R t X)) a := by
  have m : Maps (fun Y => out C (J Y) b) := fun _ v => data _ (j _ v) (lit b)
  exact Reset.cancelSecond r ((forced r d u m (fun _ _ => onRange _ _ _)
    ((Reset.cong C e .refl).trans h.symm) s t).trans h)

theorem secondRaw (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (h : Beta (R ·ₗ X) (out C a b)) (s : Quiet C X) (t : Closed)
    (j : Maps J) (e : Beta (J (anchor C)) b) : Beta (J (errorAt C R t X)) b := by
  have m : Maps (fun Y => out C a (J Y)) := fun _ v => data _ (lit a) (j _ v)
  exact Reset.cancelFirst r ((forced r d u m (fun _ _ => onRange _ _ _)
    ((Reset.cong C .refl e).trans h.symm) s t).trans h)

theorem clear (r : Realizes n C) (e : Beta (errorAt C R ident X) (anchor C)) :
    Beta X (R ·ₗ X) :=
  (identFixed X).symm.trans (((Reset.test r).mp e).trans (identFixed _))

theorem rigid (r : Realizes n C) (d : Retracts C R) (u : AllUnits C) (s : Quiet C X)
    (e : Beta (R ·ₗ X) (anchor C) ∨ (∃ b, Beta (R ·ₗ X) (out C (anchor C) b)) ∨
      ∃ a, Beta (R ·ₗ X) (out C a (anchor C))) : Fixed R X := by
  have j : Maps id := fun _ h => h
  apply Beta.symm
  apply clear r
  rcases e with e|⟨b,e⟩|⟨a,e⟩
  · exact (forced r d u j (fun _ h => h) e.symm s ident).trans e
  · exact firstRaw r d u e s ident j .refl
  · exact secondRaw r d u e s ident j .refl

end FrontierResearch.SlotReturns.Perturb
