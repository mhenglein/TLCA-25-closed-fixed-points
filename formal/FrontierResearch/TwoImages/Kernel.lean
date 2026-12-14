import FrontierResearch.TwoImages.Terms

/-! All the entries realize one transposition. The only collision
    between the two partial applications is at the two anchors. -/
namespace FrontierResearch.TwoImages.Kernel
open T Stages Terms
open Injective (box boxCongr project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {a b t u v x y z : Closed}

def End (a b x : Closed) := Beta x (box a b) ∨ Beta x (box b a)
def Rel (a b x y : Closed) := Beta x y ∨ End a b x ∧ End a b y

theorem carry (e : Beta x y) (h : End a b y) : End a b x :=
  h.imp e.trans e.trans

theorem flip (h : Rel a b x y) : Rel a b y x :=
  h.imp Beta.symm And.symm

theorem compose (l : Rel a b x y) (r : Rel a b y z) : Rel a b x z := by
  rcases l with l|l <;> rcases r with r|r
  · exact .inl (l.trans r)
  · exact .inr ⟨carry l r.1,r.2⟩
  · exact .inr ⟨l.1,carry r.symm l.2⟩
  · exact .inr ⟨l.1,r.2⟩

theorem underlying (t x : Closed) : Beta (classifier (book t) ·ₗ x) (label t x) := by
  rw [literal]
  exact .root

theorem labelCongr (t : Closed) (h : Beta x y) : Beta (label t x) (label t y) :=
  (underlying _ _).symm.trans ((Beta.app .refl h).trans (underlying _ _))

theorem reflects (h : Beta (label (box a b) x) (label (box a b) y)) : Rel a b x y :=
  Links.least (D := Rel a b) Or.inl flip compose
    (fun k => .inr ⟨.inl (firstPath a b k).red.sound,.inr (secondPath a b k).red.sound⟩)
    ((underlying _ _).trans (h.trans (underlying _ _).symm))

theorem transposition (a b : Closed) :
    Beta (label (box a b) (box a b)) (label (box a b) (box b a)) := by
  rw [literal,literal]
  exact LiteralReturn.linked ⟨0,(firstPath a b 0).red.sound.symm,(secondPath a b 0).red.sound.symm⟩

theorem endpoint (h : End a b x) :
    Beta (label (box a b) x) (label (box a b) (box a b)) :=
  h.elim (labelCongr _) fun e => (labelCongr _ e).trans (transposition a b).symm

theorem kernel : Beta (label (box a b) x) (label (box a b) y) ↔ Rel a b x y :=
  ⟨reflects,fun h => h.elim (labelCongr _) fun e => (endpoint e.1).trans (endpoint e.2).symm⟩

theorem dataCongr (t : Closed) (h : Beta x y) (g : Beta u v) :
    Beta (data t x u) (data t y v) :=
  boxCongr (labelCongr _ (boxCongr h g)) (labelCongr _ (boxCongr g h))

theorem reverse (a b : Closed) : Beta (data (box a b) a b) (data (box a b) b a) :=
  boxCongr (transposition a b) (transposition a b).symm

theorem rightEnd (h : End a b (box a x)) : Beta x b := by
  rcases h with h|h
  · exact (project h).2
  exact (project h).2.trans (project h).1

theorem leftEnd (h : End a b (box x a)) : Beta x b := by
  rcases h with h|h
  · exact (project h).1.trans (project h).2
  exact (project h).1

theorem sameLeft (h : Beta (data (box a b) a x) (data (box a b) a y)) : Beta x y := by
  rcases reflects (project h).1 with e|e
  · exact (project e).2
  exact (rightEnd e.1).trans (rightEnd e.2).symm

theorem sameRight (h : Beta (data (box a b) x a) (data (box a b) y a)) : Beta x y := by
  rcases reflects (project h).1 with e|e
  · exact (project e).1
  exact (leftEnd e.1).trans (leftEnd e.2).symm

theorem cross : Beta (data (box a b) a x) (data (box a b) y a) ↔
    (Beta x a ∧ Beta y a) ∨ (Beta x b ∧ Beta y b) := by
  constructor
  · intro h
    rcases reflects (project h).1 with e|e
    · exact .inl ⟨(project e).2,(project e).1.symm⟩
    exact .inr ⟨rightEnd e.1,leftEnd e.2⟩
  · rintro (⟨l,r⟩|⟨l,r⟩)
    · exact dataCongr _ r.symm l
    exact (dataCongr _ .refl l).trans ((reverse a b).trans (dataCongr _ r.symm .refl))

end FrontierResearch.TwoImages.Kernel
