import FrontierResearch.TwoClasses.Data

/-! The selector calculation works on arbitrary closed arguments.
    No enumeration, pattern matching on input syntax or eta is used. -/
namespace FrontierResearch.TwoClasses.Selectors
open Return Range Gate Data
open T Factor
open Injective (box boxCongr fst snd fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {x y u v a b : Closed}

def bit (x : T A) := x ·ₗ K ·ₗ K ·ₗ I
def read (x : Closed) := x ·ₗ const ident ·ₗ ident ·ₗ ident
def col (i : Nat) := box (witness i) (witness i)
def cell (x y : Closed) := read x ·ₗ (bit y ·ₗ col 0 ·ₗ col 1)
def merge (j k d e : Closed) :=
  box (j ·ₗ box (fst d) (fst e)) (k ·ₗ box (snd d) (snd e))
def alpha (j k x y : Closed) := merge j k (cell x x) (cell x y)

theorem left (x y : Closed) : Beta (K ·ₗ x ·ₗ y) x :=
  (Beta.app Beta.root .refl).trans (constApply _ _)
theorem right (x y : Closed) : Beta (const ident ·ₗ x ·ₗ y) y :=
  (Beta.app (constApply _ _) .refl).trans Beta.root

theorem bitZero : Beta (bit (witness 0)) K :=
  (Beta.app (Beta.app Beta.root .refl) .refl).trans (left _ _)
theorem bitOne : Beta (bit (witness 1)) (const ident) :=
  (Beta.app (Beta.app Beta.root .refl) .refl).trans
    ((Beta.app (left _ _) .refl).trans Beta.root)

theorem readZero : Beta (read (witness 0)) ident :=
  (Beta.app (Beta.app Beta.root .refl) .refl).trans (right _ _)
theorem readOne : Beta (read (witness 1)) ident :=
  (Beta.app (Beta.app Beta.root .refl) .refl).trans
    ((Beta.app (right _ _) .refl).trans Beta.root)

def pick (d e : Closed) :=
  lam (bit (fst (var none)) ·ₗ ren some d ·ₗ ren some e)
def program (s d e : Closed) :=
  lam (const (const (var none ·ₗ ren some s ·ₗ ren some (pick d e))))

theorem supply (s d e z p q : Closed) :
    Beta (program s d e ·ₗ z ·ₗ p ·ₗ q) (z ·ₗ s ·ₗ pick d e) := by
  apply Beta.trans (Beta.app (Beta.app Beta.root .refl) .refl)
  simp only [const,sub,BohmSeed.shift,cancel,plug]
  exact (Beta.app (constApply _ _) .refl).trans (constApply _ _)

theorem programBit (s d e : Closed) : Beta (bit (program s d e)) s :=
  (supply _ _ _ _ _ _).trans (left _ _)
theorem programRead (s d e : Closed) : Beta (read (program s d e)) (pick d e) :=
  (supply _ _ _ _ _ _).trans (right _ _)

theorem pickApply (d e X : Closed) :
    Beta (pick d e ·ₗ X) (bit (fst X) ·ₗ d ·ₗ e) := by
  apply Beta.trans Beta.root
  simp only [sub,bit,fst,cancel]
  exact .refl

theorem bitCongr (e : Beta x y) : Beta (bit x) (bit y) :=
  .app (.app (.app e .refl) .refl) .refl

theorem cellLeft (s d e : Closed) (t : Beta (bit y) K) :
    Beta (cell (program s d e) y) d := by
  have l := (Beta.app (Beta.app t (Beta.refl (m := col 0))) (Beta.refl (m := col 1))).trans (left _ _)
  have b := (bitCongr (fstBox (witness 0) (witness 0))).trans bitZero
  exact (Beta.app (programRead _ _ _) l).trans
    ((pickApply _ _ _).trans ((Beta.app (Beta.app b .refl) .refl).trans (left _ _)))

theorem cellRight (s d e : Closed) (t : Beta (bit y) (const ident)) :
    Beta (cell (program s d e) y) e := by
  have l := (Beta.app (Beta.app t (Beta.refl (m := col 0))) (Beta.refl (m := col 1))).trans (right _ _)
  have b := (bitCongr (fstBox (witness 1) (witness 1))).trans bitOne
  exact (Beta.app (programRead _ _ _) l).trans
    ((pickApply _ _ _).trans ((Beta.app (Beta.app b .refl) .refl).trans (right _ _)))

theorem readColumns (j k : Closed) (l : Beta (cell x x) (box u a))
    (r : Beta (cell x y) (box v b)) :
    Beta (alpha j k x y) (box (j ·ₗ box u v) (k ·ₗ box a b)) :=
  boxCongr (.app .refl (boxCongr ((Beta.app l .refl).trans (fstBox _ _))
    ((Beta.app r .refl).trans (fstBox _ _))))
    (.app .refl (boxCongr ((Beta.app l .refl).trans (sndBox _ _))
    ((Beta.app r .refl).trans (sndBox _ _))))

theorem fourInputs (j k u v a b u' v' a' b' : Closed) :
    ∃ x y, Beta (alpha j k x y) (box (j ·ₗ box u v) (k ·ₗ box a b)) ∧
      Beta (alpha j k y x) (box (j ·ₗ box u' v') (k ·ₗ box a' b')) :=
  ⟨program K (box u a) (box v b),program (const ident) (box v' b') (box u' a'),
   readColumns _ _ (cellLeft _ _ _ (programBit _ _ _)) (cellRight _ _ _ (programBit _ _ _)),
   readColumns _ _ (cellRight _ _ _ (programBit _ _ _)) (cellLeft _ _ _ (programBit _ _ _))⟩

theorem rawAnchors (j k : Closed) :
    Beta (alpha j k (witness 0) (witness 0)) (key j k (witness 0) (witness 0)) ∧
    Beta (alpha j k (witness 0) (witness 1)) (key j k (witness 0) (witness 1)) ∧
    Beta (alpha j k (witness 1) (witness 0)) (key j k (witness 1) (witness 0)) := by
  have l (x : Closed) (t : Beta (read x) ident) : Beta (cell x (witness 0)) (col 0) :=
    (Beta.app t ((Beta.app (Beta.app bitZero .refl) .refl).trans (left _ _))).trans Beta.root
  have r (x : Closed) (t : Beta (read x) ident) : Beta (cell x (witness 1)) (col 1) :=
    (Beta.app t ((Beta.app (Beta.app bitOne .refl) .refl).trans (right _ _))).trans Beta.root
  exact ⟨readColumns _ _ (l _ readZero) (l _ readZero),
    readColumns _ _ (l _ readZero) (r _ readZero),
    readColumns _ _ (r _ readOne) (l _ readOne)⟩

theorem anyInput (j k X : Closed) :
    ∃ x y, Beta (alpha j k x y) (gate j k ·ₗ X) ∧
      Beta (alpha j k y x) (companion j k ·ₗ X) := by
  obtain ⟨x,y,l,r⟩ := fourInputs j k (box X ident) (witness 2) (box (gate j k) X) (witness 2)
    (box (Slots.L ·ₗ X) ident) (witness 2) (box (gate j k) X) (witness 3)
  exact ⟨x,y,l.trans (gateApply _ _ _).symm,r.trans (companionApply _ _ _).symm⟩

end FrontierResearch.TwoClasses.Selectors
