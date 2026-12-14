import FrontierResearch.FiniteReturn.Outside

/-! The list can name data and also the tagged fixed inputs of its own
extension. Reversal is needed only for a loop which is actually fixed. -/
namespace FrontierResearch.FiniteReturn.Table
open T Slots Stages LiteralReturn
open SwapLabels (PairRel)
open Injective (box)
open Outside (loop)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app

abbrev Rows := Nat → Closed → Closed → Prop
abbrev Rel := Closed → Closed → Closed → Closed → Prop
variable {c : Data} {a : Rows} {R : Rel} {X Y M P t u v x y : Closed} {i j : Nat}

structure Respects (a : Rows) (R : Rel) : Prop where
  base : ∀ {u v x y}, PairRel 1 u v x y → R u v x y
  flip : ∀ {u v x y}, R u v x y → R x y u v
  trans : ∀ {u v x y r s}, R u v x y → R x y r s → R u v r s
  rev : ∀ {u v x y}, R u v x y → R v u y x
  agree : ∀ {i u v x y}, a i u v → a i x y → R u v x y

/-- A call may wait forever, or for an unbounded number of rounds.
Its own marker survives until it exposes the precise recursive step. -/
structure Call (c : Data) (i : Nat) (X : Closed) : Prop where
  initial : ∃ f t, X = f ·ₗ t ∧ Beta t (witness i)
  stops : ∀ {P}, Red X P → (∃ f t, P = f ·ₗ t ∧ Beta t (witness i)) ∨
    Red (LiteralReturn.next c X) P

inductive Node (c : Data) (a : Rows) : Closed → Closed → Closed → Prop where
  | data (u v : Closed) : Node c a (dataAt c u v) u v
  | call {Z u v : Closed} {i : Nat} : Call c i Z → a i u v →
      (Fixed (candidate c) Z → a i v u) → Node c a Z u v

inductive Tag (c : Data) (a : Rows) : Closed → Closed → Closed → Prop where
  | data (u v : Closed) : Tag c a (raw u v) u v
  | pos {X u v : Closed} : Node c a X u v → Tag c a (box X (witness 1)) u v
  | neg {X u v : Closed} : Node c a X v u → Tag c a (box X (witness 2)) u v

/-- Pending stops must identify their address. They may stay pending forever. -/
structure ListData (c : Data) (a : Rows) where
  mark : Address → Closed
  number : ∀ i, Beta (last c i) (mark i)
  unique : ∀ {i j}, Beta (mark i) (mark j) → i = j
  fst : Address → Closed
  snd : Address → Closed
  pair : ∀ k, PairRel 1 (fst (k,false)) (snd (k,false)) (fst (k,true)) (snd (k,true))
  stops : ∀ i {P}, Red (program c i) P →
    (∃ f t, P = f ·ₗ t ∧ Beta t (mark i)) ∨
    ∃ Z, Tag c a Z (fst i) (snd i) ∧ Red Z P

theorem pending {f : Closed} (l : Red (enc X (J c Y)) (f ·ₗ t))
    (r : Beta t (witness i)) : False := by
  obtain ⟨_,p,q⟩ := churchRosser.mp r
  have e : Rigid (witness i) := Factor.normalRigid (BohmSeed.tagNormal _)
  cases e.eq q
  exact pendingImpossible (l.trans (.app .refl p))

theorem stopLoop (k : Beta t (witness i)) (l : Red (loop c t) P) :
    (∃ f s, P = f ·ₗ s ∧ Beta s (witness i)) ∨
    Red (LiteralReturn.next c (loop c t)) P := by
  let d := Head.loop (payload c)
  let b := sub Head.insert (payload c)
  have h : WeakHead.Head (loop c t) (lam (sub (up (plug d)) b) ·ₗ t) := .left .root
  rcases Shorten.expose h l with p | q
  · cases p with
    | app _ r => exact .inl ⟨_,_,rfl,r.sound.symm.trans k⟩
  have g : WeakHead.Head (lam (sub (up (plug d)) b) ·ₗ t)
      (LiteralReturn.next c (loop c t)) := by
    rw [← plugPayload,loop,Head.tagged,← Head.compose]
    exact .root
  rcases Shorten.expose g q with p | r
  · cases p with
    | app _ s => exact .inl ⟨_,_,rfl,s.sound.symm.trans k⟩
  · exact .inr r

theorem basic (c : Data) (k : Beta t (witness i)) : Call c i (loop c t) :=
  ⟨⟨_,_,rfl,k⟩,fun p => stopLoop k p⟩

theorem boxed (s : Tag c a M u v) (l : Red M P) : ∃ m n, P = box m n := by
  cases s <;> obtain ⟨_,_,e,_⟩ := boxRed l <;> exact ⟨_,_,e⟩

end FrontierResearch.FiniteReturn.Table
