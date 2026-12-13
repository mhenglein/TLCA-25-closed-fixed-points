import FrontierResearch.TwoClasses.Return

/-! The return law need only hold on the displayed range. Outside that
    range the second input G is free, even on other L-fixed terms. -/
namespace FrontierResearch.TwoClasses.Range
open Return
open T Slots
open Injective (box boxCongr project)
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {H G X Y a b c d : Closed}

def pairSlot (h a b : T A) := call h ·ₗ box a b

theorem showEq (H a b : Closed) : Beta (showPair H a b)
    (enc (pairSlot H a b) (pairSlot H b a)) :=
  encCongr .refl (.app .refl (turnBox _ _))

theorem showCongr (H : Closed) (l : Beta a c) (r : Beta b d) :
    Beta (showPair H a b) (showPair H c d) :=
  encCongr (.app .refl (boxCongr l r)) (.app .refl (turnCongr (boxCongr l r)))

theorem exchange (H a b : Closed) :
    Beta (L ·ₗ showPair H a b) (showPair H b a) :=
  (Beta.app .refl (showEq _ _ _)).trans ((swap _ _).trans (showEq _ _ _).symm)

theorem flipStep (H a b : Closed) :
    Beta (step H (box a b)) (box (H ·ₗ showPair H a b) (H ·ₗ showPair H b a)) :=
  boxCongr .refl (.app .refl ((encCongr (.app .refl (turnBox a b)) .refl).trans
    (showEq _ _ _).symm))

theorem returnSlot (H a b : Closed) :
    Beta (pairSlot H a b) (pairSlot H (H ·ₗ showPair H a b) (H ·ₗ showPair H b a)) :=
  (advance _ _).sound.trans (.app .refl (flipStep _ _ _))

theorem returnPair (H a b : Closed) :
    Beta (showPair H a b) (showPair H (H ·ₗ showPair H a b) (H ·ₗ showPair H b a)) :=
  (showEq _ _ _).trans ((encCongr (returnSlot _ _ _) (returnSlot _ _ _)).trans
    (showEq _ _ _).symm)

theorem showIff (read : Reads H) :
    Beta (showPair H a b) (showPair H c d) ↔ Related H (box a b) (box c d) := by
  constructor
  · intro e
    exact (kernel read).mp (recover e).1
  · intro r
    have t : Related H (box b a) (box d c) := by
      rcases r with r | r | r
      · exact .inl ((turnBox _ _).symm.trans ((turnCongr r).trans (turnBox _ _)))
      · right; left
        have s := project (r.trans (flipStep _ _ _))
        exact (boxCongr s.2 s.1).trans (flipStep _ _ _).symm
      · right; right
        have s := project ((flipStep _ _ _).symm.trans r)
        exact (flipStep _ _ _).trans (boxCongr s.2 s.1)
    exact (showEq _ _ _).trans
      ((encCongr ((kernel read).mpr r) ((kernel read).mpr t)).trans (showEq _ _ _).symm)

theorem symmetricIff (read : Reads H) :
    Fixed L (showPair H a b) ↔ Beta a b := by
  constructor
  · intro f
    have e := f.symm.trans (exchange H a b)
    have k := (showIff read).mp e
    have u : Beta (H ·ₗ showPair H a b) (H ·ₗ showPair H b a) := .app .refl e
    rcases k with k | k | k
    · exact (project k).1
    · have t := project (k.trans (flipStep _ _ _))
      exact t.1.trans (u.symm.trans t.2.symm)
    · have t := project ((flipStep _ _ _).symm.trans k)
      exact t.2.symm.trans (u.symm.trans t.1)
  · intro e
    exact (exchange _ _ _).trans (showCongr H e.symm e)

def Returns (H G : Closed) : Prop :=
  ∀ a b, Beta (G ·ₗ showPair H a b) (H ·ₗ showPair H b a)

def retract (H G : Closed) : Closed :=
  lam (value (ren some (call H)) (box (ren some H ·ₗ var none) (ren some G ·ₗ var none)))

theorem retractApply (H G X : Closed) :
    Beta (retract H G ·ₗ X) (showPair H (H ·ₗ X) (G ·ₗ X)) := by
  apply Beta.trans Beta.root
  simp only [value,encSub,sub,turnSub,Injective.subBox,cancel]
  exact .refl

theorem retractFix (h : Returns H G) (a b : Closed) :
    Fixed (retract H G) (showPair H a b) :=
  (retractApply _ _ _).trans
    ((showCongr H .refl (h a b)).trans (returnPair _ _ _).symm)

theorem act (h : Returns H G) (a b : Closed) :
    Beta (Projection.after (retract H G) ·ₗ showPair H a b) (showPair H b a) :=
  (Projection.afterApply _ _).trans
    ((Beta.app .refl (retractFix h _ _)).trans (exchange _ _ _))

/-- All closed fixed classes. No assumption that a fixed point was
    obtained by a particular choice of a fixed point combinator. -/
theorem allFixed (h : Returns H G) (read : Reads H) (X : Closed) :
    Fixed (Projection.after (retract H G)) X ↔ ∃ a, Beta X (showPair H a a) := by
  constructor
  · intro f
    have e := f.symm.trans ((Projection.afterApply _ _).trans
      ((Beta.app .refl (retractApply _ _ _)).trans (exchange _ _ _)))
    have s := (act h _ _).symm.trans ((Beta.app .refl e.symm).trans (f.trans e))
    have t := (symmetricIff read).mp ((exchange _ _ _).trans s)
    exact ⟨_,e.trans (showCongr H t .refl)⟩
  · rintro ⟨a,e⟩
    exact (Beta.app .refl e).trans ((act h a a).trans e.symm)

def Fresh (H a : Closed) : Prop := ∀ u v, ¬ Beta a (H ·ₗ showPair H u v)

theorem roots (read : Reads H) (l : Fresh H a) (r : Fresh H c) :
    Beta (pairSlot H a b) (pairSlot H c d) ↔ Beta a c ∧ Beta b d := by
  constructor
  · intro h
    rcases (kernel read).mp h with h | h | h
    · exact project h
    · exact (l _ _ (project (h.trans (flipStep _ _ _))).1).elim
    · exact (r _ _ (project (h.symm.trans (flipStep _ _ _))).1).elim
  · intro e
    exact .app .refl (boxCongr e.1 e.2)

/-- A common convenience for retaining an extra field in the return code. -/
def Boxed (H : Closed) : Prop := ∀ X, ∃ a b, Beta (H ·ₗ X) (box a b)

theorem twoNotBox (X a b : Closed) : ¬ Beta (const (const X)) (box a b) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,rfl,t⟩ := Shorten.binder l
  obtain ⟨_,z,w⟩ := Shorten.binder r
  cases T.lam.inj z
  obtain ⟨_,j,_⟩ := Shorten.binder t
  obtain ⟨_,_,k,_,_⟩ := Payload.aRed w
  cases j.symm.trans k

theorem freshTwo (h : Boxed H) (X : Closed) : Fresh H (const (const X)) := by
  intro u v e
  obtain ⟨_,_,p⟩ := h (showPair H u v)
  exact twoNotBox X _ _ (e.trans p)

def outside (H X : Closed) := showPair H (const (const X)) (const (const X))

theorem outsideIff (h : Boxed H) (read : Reads H) :
    Beta (outside H X) (outside H Y) ↔ Beta X Y := by
  constructor
  · intro e
    have u := ((roots read (freshTwo h X) (freshTwo h Y)).mp (recover e).1).1
    have t := (constApply _ ident).symm.trans ((Beta.app u .refl).trans (constApply _ _))
    exact (constApply _ ident).symm.trans ((Beta.app t .refl).trans (constApply _ _))
  · intro e
    have t : Beta (const (const X)) (const (const Y)) :=
      .lam (Factor.weaken (.lam (Factor.weaken e some)) some)
    exact showCongr _ t t

theorem many (h : Returns H G) (read : Reads H) (z : Boxed H) :
    Infinite (Projection.after (retract H G)) :=
  ⟨fun i => outside H (witness i),fun _ => act h _ _,
    fun i j p => witnessDistinct i j ((outsideIff z read).mp p)⟩

end FrontierResearch.TwoClasses.Range
