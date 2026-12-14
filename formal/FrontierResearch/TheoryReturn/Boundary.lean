import FrontierResearch.TheoryReturn.Weight
import FrontierResearch.TheoryReturn.Exact

/-! If coordinatewise projection fails, each end reaches its first whole
    replacement along a strictly shorter path. The two ends are treated
    separately. Only one data endpoint may occur in a path. -/
namespace FrontierResearch.TheoryReturn.Boundary
open T Factor Slots Recurrence LiteralReturn Stages SuffixReturn Rules Edge Transport Path Descent
open Bohm (closedIn)

open SwapLabels (pairRelReverse)
variable {g : Frame} {A : Type} {m n a b c d : T A} {k : Nat} {f : Family}
variable {p q : Pair} {X Y : Closed}

def Reach (g : Frame) (k : Nat) (a b : T A) :=
  ∃ i, i < k ∧ ∃ u v w z, Chain g i a u ∧ Chain g i b v ∧ Slot g u v w z

theorem project (l : Shape a b m) (r : Shape c d n) (t : Chain g k m n) :
    (Chain g k a c ∧ Chain g k b d) ∨ Reach g k a b := by
  induction t generalizing a b with
  | nil =>
    obtain ⟨rfl,rfl⟩ := l.det r rfl
    exact .inl ⟨.nil,.nil⟩
  | cons e _ ih =>
    obtain ⟨_,_,s,h|h⟩ := carry l e
    · rcases ih s r with ⟨x,y⟩|⟨i,lt,_,_,_,_,x,y,z⟩
      · exact .inl ⟨.cons h.1 x,.cons h.2 y⟩
      · exact .inr ⟨i+1,Nat.succ_lt_succ lt,_,_,_,_,.cons h.1 x,.cons h.2 y,z⟩
    · exact .inr ⟨0,Nat.zero_lt_succ _,_,_,_,_,.nil,.nil,h⟩

theorem eitherEnd (l : Shape a b m) (r : Shape c d n) (t : Chain g k m n) :
    (Chain g k a c ∧ Chain g k b d) ∨ (Reach g k a b ∧ Reach g k c d) := by
  rcases project l r t with h|h
  · exact .inl h
  rcases project r l t.symm with v|v
  · exact .inl ⟨v.1.symm,v.2.symm⟩
  exact .inr ⟨h,v⟩

structure Choice where
  probe : Mark.Probe
  dst : Pair
  valid : dst = probe.l ∨ dst = probe.r

abbrev src (g : Choice) := g.probe.setup
abbrev CellAt (g : Choice) (p : Pair) := value (src g) p.1 p.2
abbrev Choice.frame (g : Choice) : Frame :=
  ⟨CellAt g g.probe.l, CellAt g g.probe.r.swap, CellAt g g.dst, CellAt g g.dst.swap⟩

variable {ch : Choice}

theorem cell (h : Lit (CellAt ch p) a) : Mark.Cell ch.probe p a := by
  obtain ⟨x,u,rfl⟩ := h
  have l := Bridge.literal ch.probe p
  rw [closedIn,BohmSeed.renAsSub]
  exact (l.move u).keep _

theorem row (h : Line ch.frame a b c d) : Mark.Row ch.probe a b c d :=
  ⟨cell h.1,cell h.2.1,ch.dst,ch.valid,cell h.2.2.1,cell h.2.2.2⟩

theorem anchor (h : Slot ch.frame a b c d) : Mark.Anchor ch.probe a b c d :=
  h.imp (fun e => e.imp row row) (fun e => e.imp row row)

theorem old (h : Step ch.frame m n) : Mark.Match ch.probe m n := by
  induction h with
  | v => exact .v _
  | ap _ _ l r => exact .ap l r
  | abs _ j => exact .abs j
  | mark l r s => exact .mark l r (anchor s)

theorem changed (h : Meet ch.frame k m n) : Change (src ch) ch.probe.l ch.probe.r m n := by
  obtain ⟨_,_,l,r,t⟩ := h
  refine .trans (.beta l.sound) (.trans ?_ (.beta r.sound.symm))
  clear l r
  induction t with
  | nil => exact .beta .refl
  | cons e _ ih => exact .trans (Bridge.matched (old e)) ih

open RawChange.Ground (generated along)
abbrev Added (ch : Choice) := Equations.Extend (mixed (src ch) ch.probe.l ch.probe.r) (datum (src ch) ch.dst)

theorem trace (h : Added ch X Y) : ∃ k, Meet ch.frame k X Y := by
  apply extension
  refine RawChange.Ground.least (generated _) ?_ h
  rintro _ _ ⟨rfl,rfl⟩
  have e : Eqn ch.frame (enc ch.frame.a ch.frame.b) (enc ch.frame.c ch.frame.d) := .add ⟨rfl,rfl⟩
  exact along (generated _) e (encCongr (labels _ _ _).symm (labels _ _ _).symm) (outs _ _ _).symm

theorem toggle {j : Nat} {b : Bool} (h : Accept f j b X p) : Accept f j (!b) X p.swap := by
  obtain ⟨u,r,e⟩ := h
  refine ⟨u,r,?_⟩
  cases b <;> exact pairRelReverse e

theorem reverse {probe : Mark.Probe} (h : Goes probe f p q) : Goes probe f p.swap q.swap := by
  induction h with
  | rel e => exact .rel (pairRelReverse e)
  | components l r => exact .components r l
  | row l r t => exact .row (toggle l) (toggle r) t
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

def Earlier (g : Choice) (f : Family) (k : Nat) :=
  ∀ {i}, i < k → ∀ {p q : Pair} {X Y : Closed},
    Red (CellAt g p) X → Red (CellAt g q) Y → Chain g.frame i X Y → Goes g.probe f p q

structure Guard (g : Choice) (f : Family) : Prop where
  diff : ¬ Goes g.probe f g.probe.l g.probe.r
  fixed : Goes g.probe f g.dst.swap g.dst

variable {g : Choice}

theorem reaches (guard : Guard g f) (ih : Earlier g f k)
    (x : Red (CellAt g p) X) (y : Red (CellAt g p.swap) Y) (s : Reach g.frame k X Y) :
    Goes g.probe f p g.dst := by
  obtain ⟨_,lt,_,_,_,_,l,r,(h|h)|(h|h)⟩ := s
  · have a := ih lt x (Lit.red h.1) l
    have b := ih lt y (Lit.red h.2.1) r
    exact (guard.diff (a.symm.trans (reverse b))).elim
  · have a := ih lt x (Lit.red h.2.1) l
    have b := ih lt y (Lit.red h.1) r
    exact (guard.diff (b.symm.trans (reverse a))).elim
  · exact ih lt x (Lit.red h.2.2.1) l
  · exact (ih lt x (Lit.red h.2.2.2) l).trans guard.fixed

end FrontierResearch.TheoryReturn.Boundary
