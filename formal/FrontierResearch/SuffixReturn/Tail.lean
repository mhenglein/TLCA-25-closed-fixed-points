import FrontierResearch.SuffixReturn.Controls

/-! A suffix is witnessed by one finite conversion of terms.
    Separation need only occur cofinally among the heads. -/
namespace FrontierResearch.SuffixReturn.Tail
open T Stages Slots SwapLabels LiteralReturn Rules Maps
open Injective (box fst snd fstBox sndBox)
local infixl:70 " ·ₗ " => T.app

def drop : Nat → Closed → Closed
  | 0, X => X
  | n+1, X => snd (drop n X)

structure Stream where
  seq : Nat → Pair → Closed
  head : Nat → Pair → Closed
  read : ∀ n p, Beta (seq n p) (box (head n p) (seq (n+1) p))
  separates : ∀ {p q}, ∀ n, (∀ m, n ≤ m → Beta (head m p) (head m q)) → E p q

def Same (s : Stream) (X : Closed) (p : Pair) :=
  ∃ n, Beta (drop n X) (s.seq n p)

def Seen (s : Stream) (X : Closed) (p : Pair) :=
  ∃ a b, Beta X (enc a b) ∧ Same s a p ∧ Same s b p.swap

variable {s : Stream} {X Y H : Closed} {n m j : Nat} {p q : Pair} {c : Data} {f : Family}

theorem later (s : Stream) (b : Beta (drop n X) (s.seq n p)) (h : n ≤ m) :
    Beta (drop m X) (s.seq m p) := by
  induction h with
  | refl => exact b
  | step _ ih => exact (Beta.app (ih.trans (s.read _ _)) .refl).trans (sndBox _ _)

theorem equal (a : Same s X p) (b : Same s Y q) (g : Beta X Y) : E p q := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  apply s.separates (max i j)
  intro m t
  have d : Beta (drop m X) (drop m Y) := by
    clear t
    induction m with
    | zero => exact g
    | succ _ ih => exact .app ih .refl
  have l := (later s u (Nat.le_trans (Nat.le_max_left _ _) t)).trans (s.read _ _)
  have r := (later s v (Nat.le_trans (Nat.le_max_right _ _) t)).trans (s.read _ _)
  exact (Injective.project (l.symm.trans (d.trans r))).1

theorem sound (a : Seen s X p) (b : Seen s Y q) (g : Beta X Y) : E p q := by
  obtain ⟨_,_,l,u,_⟩ := a
  obtain ⟨_,_,r,v,_⟩ := b
  exact equal u v (recover (l.symm.trans (g.trans r))).1

theorem atStart (s : Stream) (p : Pair) : Seen s (enc (s.seq 0 p) (s.seq 0 p.swap)) p :=
  ⟨_,_,.refl,⟨0,.refl⟩,⟨0,.refl⟩⟩

theorem skips (s : Stream) (p : Pair) (u v : Closed) :
    Seen s (enc (box u (s.seq 1 p)) (box v (s.seq 1 p.swap))) p :=
  ⟨_,_,.refl,⟨1,sndBox _ _⟩,⟨1,sndBox _ _⟩⟩

def Extends (f : Family) (j : Nat) (s : Stream) :=
  ∀ {X p}, Seen s X p → Accept f j false X p

theorem send (a : Extends f j s) (t : Total f j) (i : Incoming c f) (g : Covers c)
    (x : Seen s X p) : Beta (both c j false ·ₗ X) (datum c p) := by
  obtain ⟨q,b⟩ := t X
  have e : Accept f j false X q := ⟨q,b,.inl ⟨.refl,.refl⟩⟩
  exact (bothApply i b false).trans (datumE g (consistent e (a x) .refl))

theorem noTwo (a : Extends f j s) (h : Requests c f)
    (l : Seen s (H ·ₗ datum c p) p) (r : Seen s (H ·ₗ datum c q) q) : E p q :=
  one h (a l) (a r)

end FrontierResearch.SuffixReturn.Tail
