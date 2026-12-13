import FrontierResearch.RawChange.Ground

/-! Changing two raw arguments in a three-point observation. Only the
    forward implication needs the faces supplied by the open diagrams. -/
namespace FrontierResearch.RawChange.Action
open T Factor Slots Projection SwapLabels Ground
open Injective (box fstBox sndBox)
local infixl:70 " ·ₗ " => T.app

def left (C : Closed) := out C (witness 0) (witness 0)
def right (C : Closed) := out C (witness 0) (witness 1)

def Saw (s t w x y z : Closed) : Prop :=
  ∃ h : Closed, Beta (h ·ₗ s) x ∧ Beta (h ·ₗ t) y ∧ Beta (h ·ₗ w) z

def Step (s t w x y : Closed) := Saw s t w x x y

def Faces (C J a b : Closed) : Prop :=
  (∀ x y, Beta (J ·ₗ out C a b ·ₗ x ·ₗ y) (out C x y)) ∧
  (∀ x y, Beta (J ·ₗ out C x y ·ₗ a ·ₗ b) (out C x y))

def joint (J h f g : Closed) : Closed :=
  lam (ren some J ·ₗ (ren some h ·ₗ var none) ·ₗ (ren some f ·ₗ var none) ·ₗ
    (ren some g ·ₗ var none))

variable {C s t w x y z a b d e J : Closed} {r l : Rel}

theorem jointEq (J h f g s : Closed) :
    Beta (joint J h f g ·ₗ s) (J ·ₗ (h ·ₗ s) ·ₗ (f ·ₗ s) ·ₗ (g ·ₗ s)) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel]
  exact .refl

theorem atPoint {h f g t u v : Closed}
    (p : Beta (h ·ₗ s) t) (q : Beta (f ·ₗ s) u) (j : Beta (g ·ₗ s) v) :
    Beta (joint J h f g ·ₗ s) (J ·ₗ t ·ₗ u ·ₗ v) :=
  (jointEq _ _ _ _ _).trans (.app (.app (.app .refl p) q) j)

theorem change (k : Faces C J a b)
    (h : Saw s t w (left C) (right C) (out C a b))
    (f : Step s t w a x) (g : Step s t w b y) :
    Saw s t w (left C) (right C) (out C x y) := by
  obtain ⟨h,p,q,u⟩ := h
  obtain ⟨f,i,j,v⟩ := f
  obtain ⟨g,m,n,l⟩ := g
  exact ⟨joint J h f g,(atPoint p i m).trans (k.2 _ _),
    (atPoint q j n).trans (k.2 _ _),(atPoint u v l).trans (k.1 x y)⟩

theorem leftFixed (C : Closed) : Fixed L (left C) := exchange .refl

theorem rightFixed (h : Realizes 1 C) : Fixed L (right C) := by
  apply (fixedIff (a := witness 0) (b := witness 1) .refl).mpr
  exact (h _ _ _ _).mpr (pairRelSwapSelf (1 : Fin 2))

theorem apart (h : Realizes 1 C) : ¬ Beta (left C) (right C) := by
  intro k
  exact (by decide : (0 : Fin 2) ≠ 1) (distinct h (recover k).1)

theorem reverseSaw (k : Realizes 1 C) (h : Saw s t w (left C) (right C) (out C a b)) :
    Saw s t w (left C) (right C) (out C b a) := by
  obtain ⟨h,p,q,u⟩ := h
  exact ⟨plugArg L h,
    (argEq _ _ _).trans ((Beta.app .refl p).trans (leftFixed _)),
    (argEq _ _ _).trans ((Beta.app .refl q).trans (rightFixed k)),
    (argEq _ _ _).trans (exchange u)⟩

/-- Two separate theories, each preserving the distinction. -/
structure Both (C s t w : Closed) (r l : Rel) : Prop where
  first : Theory r
  second : Theory l
  toFirst : r w s
  toSecond : l w t
  firstNe : ¬ r (left C) (right C)
  secondNe : ¬ l (left C) (right C)

def Split (C : Closed) (r l : Rel) (x : Closed) : Prop :=
  r x (left C) ∧ l x (right C)

theorem stepIn (k : Theory r) (hit : r w s) (h : Step s t w x y) : r x y := by
  obtain ⟨f,i,_,u⟩ := h
  exact along k (context k f (k.flip hit)) i u

theorem stepInSecond (k : Theory r) (hit : r w t) (h : Step s t w x y) : r x y := by
  obtain ⟨f,_,i,u⟩ := h
  exact along k (context k f (k.flip hit)) i u

theorem observed (k : Both C s t w r l)
    (h : Saw s t w (left C) (right C) z) : Split C r l z := by
  obtain ⟨f,i,j,u⟩ := h
  exact ⟨along k.first (context k.first f k.toFirst) u i,
    along k.second (context k.second f k.toSecond) u j⟩

/-- Includes backwards changes and any closed context. No claim that
    each such change can actually be performed by an observer. -/
inductive Moves (C s t w z : Closed) : Closed → Prop where
  | start : Moves C s t w z z
  | conv {x y : Closed} : Moves C s t w z x → Beta x y → Moves C s t w z y
  | swap {x : Closed} : Moves C s t w z x → Moves C s t w z (L ·ₗ x)
  | raw {a b x y : Closed} : Moves C s t w z (out C a b) →
      Gen (Step s t w) a x → Gen (Step s t w) b y → Moves C s t w z (out C x y)

theorem rawIn (h : Theory r) (u : r a x) (v : r b y) : r (out C a b) (out C x y) :=
  slots h (labels h u v) (labels h v u)

theorem preserve (c : Realizes 1 C) (k : Both C s t w r l)
    (h : Split C r l z) (m : Moves C s t w z x) : Split C r l x := by
  induction m with
  | start => exact h
  | conv _ e i =>
    exact ⟨k.first.chain (k.first.base e.symm) i.1,
      k.second.chain (k.second.base e.symm) i.2⟩
  | swap _ i =>
    exact ⟨k.first.chain (context k.first L i.1) (k.first.base (leftFixed _)),
      k.second.chain (context k.second L i.2) (k.second.base (rightFixed c))⟩
  | raw _ e f i =>
    have a := least k.first (stepIn k.first k.toFirst (t := t)) e
    have b := least k.first (stepIn k.first k.toFirst (t := t)) f
    have u := least k.second (stepInSecond k.second k.toSecond (s := s)) e
    have v := least k.second (stepInSecond k.second k.toSecond (s := s)) f
    exact ⟨k.first.chain (k.first.flip (rawIn k.first a b)) i.1,
      k.second.chain (k.second.flip (rawIn k.second u v)) i.2⟩

theorem miss (c : Realizes 1 C) (k : Both C s t w r l)
    (h : Saw s t w (left C) (right C) z) (m : Moves C s t w z x) :
    ¬ Beta x (left C) ∧ ¬ Beta x (right C) := by
  obtain ⟨i,j⟩ := preserve c k (observed k h) m
  exact ⟨fun b => k.secondNe (k.second.chain (k.second.base b.symm) j),
    fun b => k.firstNe (k.first.chain (k.first.flip i) (k.first.base b))⟩

theorem stay (s t w x : Closed) : Step s t w x x :=
  ⟨const x,constApply _ _,constApply _ _,constApply _ _⟩

def pick (b : Closed) := lam (var none ·ₗ ren some b)

theorem pickEq (b x : Closed) : Beta (pick b ·ₗ x) (x ·ₗ b) := by
  apply Beta.trans Beta.root
  rw [sub,cancel]
  exact .refl

theorem first (x y : Closed) : Beta (pick K ·ₗ box x y) x :=
  (pickEq _ _).trans (fstBox x y)

theorem second (x y : Closed) : Beta (pick (const I) ·ₗ box x y) y :=
  (pickEq _ _).trans (sndBox x y)

/-- At these three inputs a genuine change from a proper pair to the
    diagonal works. The second projection supplies the change. -/
theorem diagonalTest (h : Faces C J (witness 0) (witness 2)) :
    Saw (box (left C) (witness 2)) (box (right C) (witness 2))
      (box (out C (witness 0) (witness 2)) (witness 0)) (left C) (right C) (left C) :=
  change h ⟨pick K,first _ _,first _ _,first _ _⟩ (stay _ _ _ _)
    ⟨pick (const I),second _ _,second _ _,second _ _⟩

end FrontierResearch.RawChange.Action
