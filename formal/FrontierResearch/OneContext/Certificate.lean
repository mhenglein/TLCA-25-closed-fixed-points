import FrontierResearch.OneContext.Tree
import FrontierResearch.SuffixReturn.Maps

namespace FrontierResearch.OneContext.Certificate
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open LiteralReturn Stages SuffixReturn SuffixReturn.Rules
open Reversible (Eqn)

inductive Raw (s t : Closed) : Pair → Pair → Prop where
  | same {p q} : E p q → Raw s t p q
  | coords {p q : Pair} : Eqn s t p.1 q.1 → Eqn s t p.2 q.2 → Raw s t p q
  | flip {p q} : Raw s t p q → Raw s t q p
  | chain {p q w} : Raw s t p q → Raw s t q w → Raw s t p w

variable {C s t X Y : Closed} {p q : Pair} {c : Data} {f : Family}

theorem atBeta (e : Beta s t) (h : Eqn s t X Y) : Beta X Y :=
  least betaTheory (fun ⟨a,b⟩ => a ▸ b ▸ e) h

theorem sound (e : Beta s t) (h : Raw s t p q) : E p q := by
  induction h with
  | same a => exact a
  | coords a b => exact .inl ⟨atBeta e a,atBeta e b⟩
  | flip _ i => exact flipE i
  | chain _ _ i j => exact transE i j

theorem sufficient (g : Realizes 1 C) (h : Raw s t p q) :
    Eqn s t (out C p.1 p.2) (out C q.1 q.2) := by
  induction h with
  | same a => exact .base (Slots.encCongr ((g _ _ _ _).mpr a) ((g _ _ _ _).mpr (pairRelReverse a)))
  | coords a b =>
    exact RawChange.Ground.slots (generated _) (RawChange.Ground.labels (generated _) a b)
      (RawChange.Ground.labels (generated _) b a)
  | flip _ i => exact .flip i
  | chain _ _ i j => exact .chain i j

abbrev Rows := List (Closed × Pair)
def Safe (l : Rows) :=
  ∀ u ∈ l, ∀ v ∈ l, Raw u.1 v.1 u.2 v.2

theorem compatible {l : Rows} (a : Safe l) (i : (X,p) ∈ l) (j : (Y,q) ∈ l)
    (e : Beta X Y) : E p q := sound e (a _ i _ j)

/-- The rows can be fixed before building the classifier. Their syntax
    does not use c. Totality includes the extension of a partial request. -/
def Includes (f : Family) :=
  ∀ l, Safe l → ∃ j, Maps.Total f j ∧ ∀ x p, (x,p) ∈ l → Accept f j false x p

def replace (c : Data) (a : Closed × Pair) := (a.1,datum c a.2)

theorem pass (i : Maps.Incoming c f) (g : Covers c) (u : Includes f)
    {l : Rows} (a : Safe l) : Tree.Fits (op c 0) (l.map (replace c)) := by
  obtain ⟨j,t,w⟩ := u _ a
  refine ⟨Maps.both c j false,?_,?_⟩
  · intro x
    obtain ⟨p,r⟩ := t x
    exact (onRange (op c 0) p.1 p.2).transport (Maps.bothApply i r false)
  · intro x y l'
    obtain ⟨⟨v,p⟩,m,n⟩ := List.mem_map.mp l'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj n.symm
    obtain ⟨_,r,h⟩ := w _ _ m
    exact (Maps.bothApply i r false).trans (Maps.datumE g h)

theorem turn (h : Raw s t p q) : Raw t s q p := by
  have rev : ∀ {x y}, Eqn s t x y → Eqn t s x y :=
    fun r => least (generated _) (by rintro _ _ ⟨rfl,rfl⟩; exact .flip (.add ⟨rfl,rfl⟩)) r
  apply Raw.flip
  induction h with
  | same a => exact .same a
  | coords a b => exact .coords (rev a) (rev b)
  | flip _ i => exact .flip i
  | chain _ _ i j => exact .chain i j

theorem twoRows (h : Raw X Y p q) : Safe [(X,p),(Y,q)] := by
  intro a i b j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact .same (.inl ⟨.refl,.refl⟩)
  · exact h
  · exact turn h
  · exact .same (.inl ⟨.refl,.refl⟩)

end FrontierResearch.OneContext.Certificate
