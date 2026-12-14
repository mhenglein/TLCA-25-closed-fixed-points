import FrontierResearch.FiniteSections.Live
import FrontierResearch.OpenProbe.Cut
import FrontierResearch.Flexible

/-! A free tag specializes literally to every normal seed. An endpoint
independent of the tag is too small for a sufficiently large specialization. -/
namespace FrontierResearch.FiniteSections.Tag
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Live
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it)
variable {B : Type} {e : Program} {c : T Unit}

def wing (e : Program) (t : T A) :=
  lam (const (emit e (var none ·ₗ var none ·ₗ ren some t)))

def call (F : Closed) (t : T A) :=
  let e := compile F
  wing e t ·ₗ wing e t ·ₗ t ·ₗ run ·ₗ dataTerm e

theorem wingSub (e : Program) (t : T A) (s : A → T B) :
    sub s (wing e t) = wing e (sub s t) := by
  rw [wing,sub,const,sub,shift,emitSub,sub,shift]; rfl

theorem callSub (F : Closed) (t : T A) (s : A → T B) :
    sub s (call F t) = call F (sub s t) := by
  simp only [call,sub,wingSub,dataTerm,subFold]; rfl

theorem wingTag (e : Program) (i : Nat) : wing e (tag i : T A) = half e i := by
  rw [wing,tagRen]; rfl

theorem literal (F : Closed) (i : Nat) : call F (tag i : Closed) = sol F i := by
  simp only [call,wingTag]; rfl

theorem unfoldWing (e : Program) (a b : T A) :
    Beta (wing e a ·ₗ wing e b) (const (emit e (wing e b ·ₗ wing e b ·ₗ a))) := by
  apply Beta.trans Beta.root
  rw [const,sub,shift,emitSub,sub,cancel]; exact .refl

theorem fixed (F t : Closed) : Fixed F (call F t) := by
  apply readFixed
  exact (packRead _ _).symm.trans
    ((Beta.app (unfoldWing _ _ _) .refl).trans (constApply _ _)).symm

def picker (F : Closed) : Closed := lam (call F (var none))

theorem applyPicker (F t : Closed) : Beta (picker F ·ₗ t) (call F t) := by
  apply Beta.trans Beta.root
  rw [callSub]; exact .refl

theorem same (h : ¬ Infinite F) (t u : Closed) : Beta (call F t) (call F u) := by
  have f (x : Closed) : Fixed F (picker F ·ₗ x) :=
    (Beta.app .refl (applyPicker F x)).trans ((fixed F x).trans (applyPicker F x).symm)
  obtain ⟨z,a⟩ := Flexible.finite h
  exact (applyPicker F t).symm.trans (((a _ _ (f z) (f t)).symm.trans
    (a _ _ (f z) (f u))).trans (applyPicker F u))

theorem changed (c : T Unit) (s : A → T B) (x : T A) :
    sub s (useAt c x) = useAt c (sub s x) := by
  rw [useAt,subSub]; rfl

theorem cong (c : T Unit) {x y : T A} (h : Beta x y) : Beta (useAt c x) (useAt c y) :=
  betaSub (fun _ => h) _

def Retained (t : T Unit) := ∀ W : Closed, ¬ Beta t (closedIn W)

theorem needs (h : Live F c) : Retained (useAt c (call F (var ()))) := by
  intro W e
  obtain ⟨_,p,r⟩ := churchRosser.mp e
  obtain ⟨Y,_,rfl⟩ := unrename W r
  change Red _ (closedIn Y) at p
  let i := nodes Y
  have v := subRed (fun _ => (tag i : Closed)) p
  rw [changed,callSub,sub,closedSub,closedSelf,literal] at v
  have m : Track (compile F) i Empty.elim id (useAt c (sol F i))
      (useAt c (readSeed F i (var 0))) :=
    trackSub (fun _ => tracked _ _) _
  obtain ⟨_,d,k,q⟩ := m.red v
  rw [noMarks d (smallLacks _ (Nat.le_refl _))] at q
  have t := q _ (nestChain _ _ (openPack (var ())) (Nat.le_refl k))
  rw [changed,readSeedSub,sub,Nat.sub_zero] at t
  apply h (k+1) Y
  apply (cong c (OpenProbe.Cut.power F i k (var ())).symm).trans
  change Beta _ (closedIn Y)
  change Beta _ (sub _ (closedIn Y)) at t
  rw [closedSub] at t
  exact t

end FrontierResearch.FiniteSections.Tag
