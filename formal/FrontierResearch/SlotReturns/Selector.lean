import FrontierResearch.SlotReturns.Perturb

/-! If each relevant slot admits only finitely many return values,
the feedback operator has exactly one closed fixed class for each H. -/
namespace FrontierResearch.SlotReturns.Selector
open T Factor Projection Slots SwapLabels Program Fiber Genuine Perturb
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Reset (anchor)
variable {h : Closed → Closed} {t : Closed}

variable {f g : Closed → Closed}

theorem excludes (r : Realizes n C) (d : Retracts C R) (u : AllUnits C) (s : Quiet C X)
    (y : Maps f) (z : Maps g) (e : ∀ Y, InRange C Y → Beta (f Y) (g Y))
    (j : Maps h) (a : Beta (h (anchor C)) X)
    (b : Beta (h (out C (f X) (g X))) (out C (f X) (g X))) :
    Beta X (anchor C) := by
  let E := out C (f X) (g X)
  have l : Maps fun Y => R ·ₗ h Y := fun _ v => Program.apply (lit R) (j _ v)
  have p : Beta E (R ·ₗ X) :=
    (d.2 E (onRange _ _ _)).symm.trans ((Beta.app .refl b.symm).trans
      (agreement r d u y z e l (fun _ _ => d.1 _) (.app .refl a) s))
  have m : Maps fun Y => out C (f (h Y)) (g (h Y)) :=
    fun _ v => data _ (y _ (j _ v)) (z _ (j _ v))
  have c := agreement r d u y z e m (fun _ _ => onRange _ _ _)
    ((Reset.cong C (respects y a) (respects z a)).trans p) s
  have w : Beta E (anchor C) :=
    p.trans (c.symm.trans ((Reset.test r).mpr (e _ ((onRange _ _ _).transport b))))
  exact a.symm.trans ((respects j w.symm).trans (b.trans w))

def alpha (C : Closed) := label C ident ident

def source (C q : Closed) := enc (alpha C) q

def reply (C R H q : Closed) :=
  label C (H ·ₗ q ·ₗ (R ·ₗ source C q)) (H ·ₗ q ·ₗ source C q)

theorem selector (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (s : Quiet C (source C X)) (y : Maps f) (z : Maps g)
    (a : ∀ Y, InRange C Y → Beta (f Y) (g Y))
    (e : Beta (label C (g (source C X)) (f (source C X))) X) : Beta X (alpha C) := by
  obtain ⟨U,V,_,p⟩ := necessary d
  let h := fun Y => enc (U ·ₗ Y) X
  have j : Maps h := fun _ v => Program.apply (Program.apply (lit (Slots.w ·ₗ Slots.w))
    (Program.apply (lit U) v)) (lit X)
  have l : Beta (h (anchor C)) (source C X) := encCongr (p _ _) .refl
  have b : Beta (h (out C (f (source C X)) (g (source C X))))
      (out C (f (source C X)) (g (source C X))) := encCongr (p _ _) e.symm
  exact (recover (excludes r d u s y z a j l b)).2

theorem unique (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (s : Quiet C (source C X)) (e : Beta (reply C R H X) X) : Beta X (alpha C) :=
  selector (f := fun Y => H ·ₗ X ·ₗ Y) (g := fun Y => H ·ₗ X ·ₗ (R ·ₗ Y)) r d u s
    (fun _ v => Program.apply (lit _) v)
    (fun _ v => Program.apply (lit _) (Program.apply (lit _) v))
    (fun _ h => .app .refl (d.2 _ h).symm) e

def feedback (C R H : Closed) : Closed :=
  let S := enc (ren some (alpha C)) (var none)
  lam (ren some C ·ₗ Injective.box
    (ren some H ·ₗ var none ·ₗ (ren some R ·ₗ S)) (ren some H ·ₗ var none ·ₗ S))

theorem unfoldAt (C R H X : Closed) :
    Beta (feedback C R H ·ₗ X) (reply C R H X) := by
  apply Beta.trans .root
  simp only [sub,Injective.subBox,encSub,cancel]
  exact .refl

theorem whenAlpha (r : Realizes n C) (d : Retracts C R)
    (a : Beta X (alpha C)) : Fixed (feedback C R H) X := by
  have h : InRange C (source C X) :=
    (onRange C ident ident).transport (encCongr .refl a)
  exact (unfoldAt _ _ _ _).trans ((Reset.same r (.app .refl (d.2 _ h)) .refl).trans a.symm)

theorem fixedIff (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (s : Quiet C (source C X)) : Fixed (feedback C R H) X ↔ Beta X (alpha C) :=
  ⟨fun e => unique r d u s ((unfoldAt _ _ _ _).symm.trans e),whenAlpha r d⟩

theorem singleton (r : Realizes n C) (d : Retracts C R) (u : AllUnits C) (f : Few C)
    (H : Closed) : Exactly (Fixed (feedback C R H)) 1 := by
  refine ⟨fun _ => alpha C,fun i j _ => Subsingleton.elim _ _,?_⟩
  intro X
  rw [fixedIff r d u (quiet (scarce f ⟨_,_,.refl⟩))]
  exact ⟨fun e => ⟨0,e⟩,fun ⟨_,e⟩ => e⟩

theorem manyAnswers (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (e : Fixed (feedback C R H) X) (p : ¬ Beta X (alpha C)) :
    ¬ Quiet C (source C X) := fun s => p ((fixedIff r d u s).mp e)

end FrontierResearch.SlotReturns.Selector
