import FrontierResearch.FiniteReturn.Kernel

/-! Change the proof annotation of a missing marker without adding a link
or changing the list program. Two annotations exclude every data label. -/
namespace FrontierResearch.FiniteReturn.Spare
open T Stages LiteralReturn Table Read Kernel SwapLabels
open Injective (box)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {a d r : Rows} {i j : Nat} {u v x y X Y M : Closed}

def Incl (a d : Rows) := ∀ {i u v}, a i u v → d i u v

theorem node (h : Incl a d) (p : Node c a X u v) : Node c d X u v := by
  cases p with
  | data => exact .data _ _
  | call t g k => exact .call t (h g) (fun f => h (k f))

theorem tag (h : Incl a d) (p : Tag c a X u v) : Tag c d X u v := by
  cases p with
  | data => exact .data _ _
  | pos t => exact .pos (node h t)
  | neg t => exact .neg (node h t)

def widen (s : ListData c a) (h : Incl a d) : ListData c d where
  mark := s.mark
  number := s.number
  unique := s.unique
  fst := s.fst
  snd := s.snd
  pair := s.pair
  stops i _ p := by
    rcases s.stops i p with t | ⟨_,g,k⟩
    · exact .inl t
    · exact .inr ⟨_,tag h g,k⟩

def Blank (r : Rows) (i : Nat) := ∀ u v, ¬ r i u v
def Fill (r : Rows) (i : Nat) (u v : Closed) : Rows :=
  fun j x y => r j x y ∨ (i = j ∧ u = x ∧ v = y)

theorem fill (h : Compatible r) (p : Blank r i) : Compatible (Fill r i u v) := by
  intro j a b f g l k
  rcases l with l|⟨rfl,rfl,rfl⟩ <;> rcases k with k|⟨e,rfl,rfl⟩
  · exact h l k
  · cases e; exact (p _ _ l).elim
  · exact (p _ _ k).elim
  · exact .inl ⟨.refl,.refl⟩

theorem includeBoth (u v : Closed) (i : Nat) (r : Rows) :
    Incl (Both r) (Both (Fill r i u v)) := by
  intro j x y h
  rcases h with h | h
  · exact .inl (.inl h)
  · exact .inr (.inl h)

theorem diagonal (p : Joined r u v x y) : Beta u v ↔ Beta x y := by
  induction p with
  | base p =>
    rcases p with ⟨l,k⟩ | ⟨l,k⟩ | ⟨_,l,k⟩
    · exact ⟨fun t => l.symm.trans (t.trans k),fun t => l.trans (t.trans k.symm)⟩
    · exact ⟨fun _ => k,fun _ => l⟩
    · exact ⟨fun t => (notDiagonal l t).elim,fun t => (notDiagonal k t).elim⟩
  | row => exact ⟨Beta.symm,Beta.symm⟩
  | symm _ ih => exact ih.symm
  | trans _ _ l k => exact l.trans k

theorem blankLabel (s : ListData c (Both r)) (h : Compatible r) (b : Blank r i)
    (p : Call c i X) (e : Beta (op c 1 ·ₗ X) (label (op c 0) x y)) (u v : Closed) :
    Beta u v ↔ Beta x y := by
  obtain ⟨_,l,k⟩ := churchRosser.mp ((applyOp c 1 X).symm.trans (e.trans (labels c x y)))
  let w := widen s (includeBoth u v i r)
  have f : Both (Fill r i u v) i u v := .inl (.inr ⟨rfl,rfl,rfl⟩)
  exact diagonal (Descent.compare w (respects (r := Fill r i u v) (fill (r := r) (i := i) h b)) (.pos p f (fun _ => Or.symm f)) (.data x y) l k)

theorem noFirst (s : ListData c (Both r)) (h : Compatible r) (b : Blank r i)
    (p : Call c i X) : ¬ Beta (op c 1 ·ₗ X) (label (op c 0) x y) := by
  intro e
  have g := blankLabel s h b p e
  exact witnessNe (i := 0) (j := 1) (by decide)
    ((g _ _).mpr ((g ident ident).mp .refl))

theorem noData (s : ListData c (Both r)) (h : Compatible r) (b : Blank r i)
    (p : Call c i X) (f : Fixed (candidate c) X) : ¬ Projection.InRange (op c 0) X := by
  intro g
  obtain ⟨_,_,t⟩ := Projection.rangeIff.mp g
  have a := f.symm.trans ((candidateApply _ _).trans
    (Slots.encCongr (applyOp c 2 X).symm (applyOp c 1 X).symm))
  exact noFirst s h b p (Slots.recover (a.symm.trans t)).2

theorem separate (s : ListData c (Both r)) (h : Compatible r) (b : Blank r i)
    (d : Blank r j) (p : Call c i X) (q : Call c j Y) (e : Beta X Y) : i = j := by
  by_cases k : i = j
  · exact k
  let a := Fill r i ident ident
  let w := Fill a j (witness 0) (witness 1)
  have g : Blank a j := by
    rintro u v (z|z)
    · exact d _ _ z
    · exact k z.1
  have same : Compatible w := fill (r := a) (i := j) (u := witness 0) (v := witness 1) (fill (r := r) (i := i) (u := ident) (v := ident) h b) g
  let z := widen (widen s (includeBoth ident ident i r))
    (includeBoth (witness 0) (witness 1) j a)
  have x0 : Both w i ident ident := .inl (.inl (.inr ⟨rfl,rfl,rfl⟩))
  have y0 : Both w j (witness 0) (witness 1) := .inl (.inr ⟨rfl,rfl,rfl⟩)
  obtain ⟨_,l,t⟩ := churchRosser.mp ((applyOp c 1 X).symm.trans
    ((Beta.app .refl e).trans (applyOp c 1 Y)))
  have m := Descent.compare z (respects (r := w) same) (.pos p x0 (fun _ => Or.symm x0)) (.pos q y0 (fun _ => Or.symm y0)) l t
  exact (witnessNe (by decide) ((diagonal m).mp .refl)).elim

theorem off (s : ListData c (Both r)) (h : Compatible r) (b : Blank r i) :
    ¬ Projection.InRange (op c 0) (escape c i) :=
  noData s h b (basic c .refl) (fixedEscape c i)

theorem infinite (s : ListData c (Both r)) (h : Compatible r)
    (b : ∀ i, Blank r (2*i+1)) : Infinite (candidate c) := by
  refine ⟨fun i => escape c (2*i+1),fun _ => fixedEscape _ _,?_⟩
  intro i j g
  have e := separate s h (b i) (b j) (basic c .refl) (basic c .refl) g
  omega

end FrontierResearch.FiniteReturn.Spare
