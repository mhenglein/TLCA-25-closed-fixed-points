import FrontierResearch.LabelFibers.Count

/-! All label values on known slots, joint coverage on every input, and correct answers on the data are different tests. -/
namespace FrontierResearch.LabelFibers.Contrasts
open RawChange.Ground (exactWitness allSlots)
open T Slots Projection SwapLabels SuffixReturn.Rules TheoryReturn.Anchors
open Move Catalog Stages LiteralReturn SuffixReturn SuffixReturn.Maps
open Injective (box)
local infixl:70 " ·ₗ " => T.app

variable {C M N X Y : Closed} {p q : Pair} {c : Data} {f : Family} {j : Nat}

def rawAtSlots (C M N : Closed) := ∀ x y, BothAt C M N (enc x y) (x,y)
def row (f : Family) (j : Nat) := ∀ x y, f.graph j (enc x y) (x,y)

theorem compatible {x y u v : Closed} (h : Beta X (enc x y)) (k : Beta Y (enc u v)) (e : Beta X Y) :
    E (x,y) (u,v) := .inl (recover (h.symm.trans (e.trans k)))

theorem realizeRow (i : Incoming c f) (t : Total f j) (h : row f j) :
    Full (op c 0) (answer c j false) (answer c j true) ∧
    rawAtSlots (op c 0) (answer c j false) (answer c j true) := by
  refine ⟨?_,fun x y => ⟨answerApply i (h x y) false,answerApply i (h x y) true⟩⟩
  intro X
  obtain ⟨p,l⟩ := t X
  exact ⟨p,answerApply i l false,answerApply i l true⟩

theorem universal (d : Full C M N) (w : rawAtSlots C M N) (p q : Pair) :
    Joint C (enc p.1 p.2) (enc q.1 q.2) p q :=
  ⟨_,_,d,w _ _,w _ _⟩

theorem collapses (k : Realizes 1 C) (w : rawAtSlots C M N) (x : Closed) :
    BothAt C M N (enc x x) diag := by
  have u := w x x
  have h := (k x x (witness 0) (witness 0)).mpr (.inr (.inl ⟨.refl,.refl⟩))
  exact ⟨u.1.trans h,u.2.trans h⟩

theorem wrong (k : Realizes 1 C) (w : rawAtSlots C M N) :
    ¬ NameAt C M (TheoryReturn.Anchors.point C transposed) transposed := by
  intro f
  have t := (k _ _ _ _).mpr (pairRelSwapSelf (1 : Fin 2))
  have s := (Beta.app (Beta.refl (m := M)) (encCongr .refl t.symm)).trans
    (collapses k w (name C transposed)).1
  exact mismatch ((k _ _ _ _).mp (s.symm.trans f))

theorem feedback (s : Table.ListData c f) (z : Close c f) (h : Requests c f) (w : Covers c)
    (i : Incoming c f) (t : Total f j) (b : Bool) :
    Unique (both c j b) := by
  apply Maps.unique s z h w (j := j) (b := b) (H := ident)
  exact chosen i t b (fun X => Beta.app .refl (identFixed X).symm)

def Extras (c : Data) :=
  ∀ X, Two X → ∀ b,
  Link c (box (enc X b) (witness 1)) (LiteralReturn.raw (decode X).1 (decode X).2) ∧
  Link c (box (enc X b) (witness 2)) (LiteralReturn.raw (decode X).2 (decode X).1)

theorem extraAnswer (e : Extras c) (u : Two X) (b : Closed) :
    BothAt (op c 0) (op c 1) (op c 2) (enc X b) (decode X) :=
  ⟨(applyOp _ _ _).trans ((linked (e X u b).1).trans (LiteralReturn.labels _ _ _).symm),
    (applyOp _ _ _).trans ((linked (e X u b).2).trans (LiteralReturn.labels _ _ _).symm)⟩

theorem programmed (e : Extras c) (k : Realizes 1 (op c 0)) (p : Pair) (b : Closed) :
    BothAt (op c 0) (op c 1) (op c 2) (enc (Catalog.pack p) b) p := by
  obtain ⟨x,h⟩ := unpacks p
  have u := extraAnswer e x b
  have t := (k _ _ _ _).mpr h
  exact ⟨u.1.trans t,u.2.trans (SwapLabels.reverse k t)⟩

theorem escaped (s : Schedule c) (n : ∀ a, Two (s.marker a)) (d : Covers c)
    (i j : Nat) (w : i ≠ j) : ¬ ∃ p, NameAt (op c 0) (op c 1) (enc (witness i) (witness j)) p := by
  rintro ⟨p,v⟩
  have u (q : Pair) : Proof (op c 0) (enc (witness i) (witness j))
      (TheoryReturn.Anchors.point (op c 0) q) p q :=
    oneProof v (dataEquations d _ _).1
  exact Fiber.different (Global.upper (Global.tested s n w)
    ⟨p,_,_,_,_,u diag,u transposed⟩)

def testSlot (i : Nat) := enc (witness i) ident
def rawLeft (C : Closed) := readRaw C ident (const (testSlot 0))
def rawRight (C : Closed) := readRaw C (const (testSlot 0)) ident

theorem apartSlots {i j : Nat} (h : Beta (testSlot i) (testSlot j)) : i = j :=
  witnessDistinct i j (recover h).1

theorem testNotNormal (i j : Nat) : ¬ Beta (testSlot i) (witness j) := by
  intro e
  have t (n : Nat) : Beta (testSlot n) (witness j) :=
    exactWitness (.chain (allSlots _ _ _ _) (.base e))
  exact Nat.zero_ne_one (apartSlots ((t 0).trans (t 1).symm))

theorem diagonalVaries (k : Realizes 1 C) :
    Full C (rawLeft C) (rawRight C) ∧
    BothAt C (rawLeft C) (rawRight C) (testSlot 0) diag ∧
    ∀ i j, Beta (rawLeft C ·ₗ testSlot (i+1)) (rawLeft C ·ₗ testSlot (j+1)) → i = j := by
  have l (i : Nat) : NameAt C (rawLeft C) (testSlot i) (testSlot i,testSlot 0) :=
    Move.rawAt C (identFixed _) (constApply _ _)
  have w := (k (testSlot 0) (testSlot 0) (witness 0) (witness 0)).mpr (.inr (.inl ⟨.refl,.refl⟩))
  have u : NameAt C (rawRight C) (testSlot 0) (testSlot 0,testSlot 0) :=
    Move.rawAt C (constApply _ _) (identFixed _)
  refine ⟨allRaw _ _ _,⟨(l 0).trans w,u.trans w⟩,?_⟩
  intro i j h
  rcases (k _ _ _ _).mp ((l (i+1)).symm.trans (h.trans (l (j+1)))) with e|e|⟨_,b,_⟩
  · exact Nat.succ.inj (apartSlots e.1)
  · exact (Nat.succ_ne_zero i (apartSlots e.1)).elim
  · rcases b with b|b <;> exact (testNotNormal _ _ b.1).elim

end FrontierResearch.LabelFibers.Contrasts
