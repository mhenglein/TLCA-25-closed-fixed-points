import FrontierResearch.AnchorRows.Invariant

/-! A missed class and its reverse give a test in a single extension. -/
namespace FrontierResearch.AnchorRows.Orbit
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
open Invariant TheoryReturn.Path
open TheoryReturn.Wide (frame Basic)
open RawChange.Ground (Passive Theory generated)
open Pins
local infixl:70 " ·ₗ " => T.app

/-- We may forget orientation. A rule used at tag 4 contributes the same test as at tag 3. -/
inductive Same (r : Closed → Closed → Prop) : Pair → Pair → Prop where
  | base {p q} : E p q → Same r p q
  | swap (p) : Same r p p.swap
  | raw {p q : Pair} : r p.1 q.1 → r p.2 q.2 → Same r p q
  | symm {p q} : Same r p q → Same r q p
  | trans {p q u} : Same r p q → Same r q u → Same r p u

variable {r r' : Closed → Closed → Prop} {c : Stages.Data} {g : Rule}
  {p q t : Pair} {X Y M N H : Closed}

theorem move (k : ∀ {x y}, r x y → r' x y) (e : Same r p q) : Same r' p q := by
  induction e with
  | base h => exact .base h
  | swap => exact .swap _
  | raw a b => exact .raw (k a) (k b)
  | symm _ i => exact .symm i
  | trans _ _ i j => exact .trans i j

theorem actual (h : Same Beta p q) : E p q ∨ E p q.swap := by
  induction h with
  | base e => exact .inl e
  | swap => exact .inr (Pins.refl _)
  | raw a b => exact .inl (.inl ⟨a,b⟩)
  | symm _ i => exact i.imp flipE (fun k => pairRelReverse (flipE k))
  | trans _ _ i j =>
    rcases i with u|u <;> rcases j with v|v
    · exact .inl (transE u v)
    · exact .inr (transE u v)
    · exact .inr (transE u (pairRelReverse v))
    · exact .inl (transE u (pairRelReverse v))

theorem broad {b : TheoryReturn.Edge.Frame} (h : Same (Eqn b) p q) : Same Passive p q := by
  apply move _ h
  intro x y e
  apply RawChange.Ground.least (generated _) _ e
  rintro _ _ ⟨rfl,rfl⟩
  exact RawChange.Ground.allSlots _ _ _ _

def Touched (g : Rule) (r : Closed → Closed → Prop) (p : Pair) :=
  ∃ X t, g X t ∧ Same r p t

noncomputable def color (r : Closed → Closed → Prop) (p q : Pair) :=
  Links.mark (Same r p q)

theorem unaltered (p : Pair) (e : Same r q t) : color r p q = color r p t :=
  congrArg Links.mark (propext ⟨fun a => a.trans e,fun a => a.trans e.symm⟩)

theorem test {b : TheoryReturn.Edge.Frame} (h : ¬ Touched g (Eqn b) p) :
    Invariant.Test g b (color (Eqn b) p) := by
  refine ⟨fun e => unaltered _ (.base e),fun q => unaltered _ (.symm (.swap q)),
    fun a b => unaltered _ (.raw a b),?_⟩
  intro X Y q t u v _
  exact congrArg Links.mark (propext ⟨fun k => (h ⟨_,_,u,k⟩).elim,fun k => (h ⟨_,_,v,k⟩).elim⟩)

theorem seen (d : Table.Tape c g) (m : Marks c) (x : Basic M) (y : Basic N)
    (a : ¬ Touched g (Eqn (frame c M N p)) p)
    (e : Beta (H ·ₗ Z c p) (lab c p)) (u : Beta (H ·ₗ enc M N) (lab c t)) :
    Same Passive p t := by
  have f := answer m x y (test a) d e u
  apply broad (b := frame c M N p)
  have h : Same (Eqn (frame c M N p)) p p := .base (Pins.refl _)
  by_cases j : Same (Eqn (frame c M N p)) p t
  · exact j
  · simp [color,Links.mark,h,j] at f

abbrev probe := ZeroReturn.Probes.probe
abbrev stage (c : Stages.Data) (p : Pair) (z : Closed) :=
  frame c (Injective.fst z) (Injective.snd z) p
def change (c : Stages.Data) (g : Rule) (p : Pair) (z : Closed) :=
  Touched g (Eqn (stage c p z)) p

theorem avoid (s : Histories.Search (change c g p)) (a : ¬ Touched g Beta p) :
    ZeroReturn.Search.Avoid (change c g p) := by
  apply ZeroReturn.Search.avoidable s (box (lab c p) (lab c p.swap))
  rintro z b ⟨X,t,u,k⟩
  apply a
  refine ⟨X,t,u,move ?_ k⟩
  intro w y t
  exact Equations.collapse ((ZeroReturn.Probes.cong b).trans (ZeroReturn.Probes.cover _ _)) t

/-- The map may depend on both desired targets and on the test input. -/
def Answers (c : Stages.Data) (p q : Pair) (X : Closed) :=
  ∃ H t, Beta (H ·ₗ Z c p) (lab c p) ∧ Beta (H ·ₗ Z c q) (lab c q) ∧
    Beta (H ·ₗ X) (lab c t)

theorem conflict (d : Table.Tape c g) (m : Marks c)
    (a : ¬ Touched g Beta p) (b : ¬ Touched g Beta q)
    (u : Histories.Search (change c g p)) (v : Histories.Search (change c g q))
    (ne : ¬ Same Passive p q) :
    ∃ z, OpenLabels.Wait.Zero z ∧ ¬ Answers c p q (probe z) := by
  obtain ⟨z,k,o⟩ := ZeroReturn.Search.zeroMiss (ZeroReturn.Search.union (avoid u a) (avoid v b))
  obtain ⟨l,r,_⟩ := ZeroReturn.Probes.zeroArgs k
  refine ⟨z,k,?_⟩
  rintro ⟨H,t,x,y,h⟩
  exact ne ((seen d m (.inl l) (.inl r) (fun i => o (.inl i)) x h).trans
    (seen d m (.inl l) (.inl r) (fun i => o (.inr i)) y h).symm)

theorem underLaws {V} (l : Laws (C c) H V) (p q : Pair) (X : Closed) : Answers c p q X := by
  have h (t : Pair) := (Beta.app (Beta.refl (m := H)) (outs c t.1 t.2).symm).trans
    ((l.2 _ _).trans (labels c _ _))
  obtain ⟨a,b,k,_⟩ := l.1 X
  exact ⟨H,(a,b),h p,h q,k.trans (labels c _ _)⟩

end FrontierResearch.AnchorRows.Orbit
