import FrontierResearch.AxisWeight.Leak

/-! A test for arbitrary retractions, without the list construction
    or any assumption about the solutions of modified equations. -/
namespace FrontierResearch.AxisWeight.Responses
open T Slots Projection SwapLabels
open Injective (box subBox boxCongr)
open _root_.FrontierResearch.ZeroReturn.Sequence (Universal)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C R M X B t : Closed} {w : Nat → Closed}

def Maps (C M : Closed) :=
  ∀ x y : Closed, InRange C x → InRange C y → InRange C (M ·ₗ x ·ₗ y)

def family (C R M : Closed) : Closed :=
  let lift := fun h : Closed => ren some (ren some (ren some (ren some h)))
  let s : T (Option (Option (Option (Option Empty)))) := var (some (some none))
  let x := lift R ·ₗ var (some none)
  let u := var (some (some (some none))) ·ₗ x
  lam (lam (lam (lam (lift M ·ₗ x ·ₗ enc
    (lift C ·ₗ box u s) (lift C ·ₗ box s u)))))

theorem applyFamily (C R M t s x y : Closed) :
    Beta (family C R M ·ₗ t ·ₗ s ·ₗ x ·ₗ y)
      (M ·ₗ (R ·ₗ x) ·ₗ out C (t ·ₗ (R ·ₗ x)) s) := by
  apply Beta.trans (.app (.app (.app .root .refl) .refl) .refl)
  apply Beta.trans (.app (.app .root .refl) .refl)
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,encSub,subBox,BohmSeed.shift,up,plug,cancel]
  exact .refl

def answer (C R M t B : Closed) :=
  Escape.pick (family C R M ·ₗ t) ident ident ·ₗ (t ·ₗ B)

theorem outCongr {a b x y : Closed} (C : Closed) (l : Beta a x) (r : Beta b y) :
    Beta (out C a b) (out C x y) :=
  encCongr (.app .refl (boxCongr l r)) (.app .refl (boxCongr r l))

def React (C M t B X : Closed) :=
  InRange C X ∧ Beta (M ·ₗ X ·ₗ out C (t ·ₗ X) (t ·ₗ B)) X

theorem reacts (d : Retracts C R) (m : Maps C M) (t B : Closed) :
    React C M t B (answer C R M t B) := by
  let x := answer C R M t B
  have a : Beta (M ·ₗ (R ·ₗ (ident ·ₗ x)) ·ₗ
      out C (t ·ₗ (R ·ₗ (ident ·ₗ x))) (t ·ₗ B)) x :=
    (applyFamily _ _ _ _ _ _ _).symm.trans (Escape.solves _ _ _ _)
  have i : InRange C x := (m _ _ (d.1 _) (onRange _ _ _)).transport a.symm
  have e : Beta (R ·ₗ (ident ·ₗ x)) x :=
    (Beta.app .refl (identFixed x)).trans (d.2 _ i)
  exact ⟨i,(Beta.app (.app .refl e) (outCongr C (.app .refl e) .refl)).symm.trans a⟩

def atConstant (C R M : Closed) :=
  Escape.pick (family C R M ·ₗ const ident) ident ident ·ₗ ident

theorem baseline (C R M B : Closed) :
    Beta (answer C R M (const ident) B) (atConstant C R M) :=
  .app .refl (constApply _ _)

theorem pickAs (D : Closed) :
    ∃ k : Closed, ∀ t, Beta (k ·ₗ t) (Escape.pick (D ·ₗ t) ident ident) := by
  let set := fun z : T (Option Empty) =>
    lam (lam (ren some (ren some z) ·ₗ var (some none) ·ₗ
      (ren some (ren some (ren some ident)) ·ₗ var none) ·ₗ
      (ren some (ren some (ren some ident)) ·ₗ var none)))
  refine ⟨lam (lam (ren some (ren some (Stages.Y : Closed)) ·ₗ
    (ren some (set (ren some D ·ₗ var none)) ·ₗ var none))),?_⟩
  intro t
  apply Beta.trans .root
  simp only [set,sub,BohmSeed.shift,up,plug,cancel]
  exact .refl

theorem asTerm (C R M B : Closed) :
    ∃ h : Closed, ∀ t, Beta (h ·ₗ t) (answer C R M t B) := by
  obtain ⟨k,p⟩ := pickAs (family C R M)
  refine ⟨lam ((ren some k ·ₗ var none) ·ₗ (var none ·ₗ ren some B)),?_⟩
  intro t
  apply Beta.trans .root
  simp only [sub,plug,cancel]
  exact .app (p t) .refl

open Data D Histories in
theorem compare (h x : Closed) : Histories.Search (fun y => Beta (h ·ₗ y) x) :=
  ⟨fun t d => comparison.verify (p (p (p (syntaxOf h) t) (syntaxOf x)) d),
    comparison.build.after (.pair (.pair (.pair (.fixed _) (.left .input))
      (.fixed _)) (.right .input)),fun _ => comparison.correct _ _⟩

theorem tail (w₀ : Universal w) {x : Closed} (a : ¬ Beta (atConstant C R M) x) (B : Closed) :
    ∃ n, ∀ i ≥ n, ¬ Beta (answer C R M (w i) B) x := by
  obtain ⟨h,u⟩ := asTerm C R M B
  obtain ⟨n,b⟩ := w₀.2.2 _ ⟨compare h x,const ident,fun t e v =>
    a (((u _).trans (baseline _ _ _ _)).symm.trans ((Beta.app .refl e.symm).trans v))⟩
  exact ⟨n,fun i l r => b i l ((u _).trans r)⟩

end FrontierResearch.AxisWeight.Responses
