import FrontierResearch.AnchorRows.Alternatives

/-! An actual reduct from some representative of the assigned block would suffice. -/
namespace FrontierResearch.AnchorRows.Support
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
open Pins Feedback Table Recurrence
local infixl:70 " ·ₗ " => T.app

variable {c : Stages.Data} {s : SetOfPairs} {p q : Pair} {f g : Rule} {X Y P Q : Closed}

/-- The same upper endpoint is required, with no extra confluence step. -/
def From (c : Stages.Data) (p : Pair) (Q : Closed) :=
  ∃ r, E p r ∧ Red (Z c r) Q

def Bad (c : Stages.Data) (P : Closed) :=
  ∃ p q, ¬ E p q ∧ Red (lab c p) P ∧ Red (lab c q) P

def Minimal (c : Stages.Data) (P : Closed) :=
  Bad c P ∧ ∀ Q, nodes Q < nodes P → ¬ Bad c Q

theorem minimum {P : Closed} (h : Bad c P) : ∃ M, Minimal c M := by
  by_cases v : ∃ Q, nodes Q < nodes P ∧ Bad c Q
  · obtain ⟨Q,k,u⟩ := v
    exact minimum u
  · exact ⟨P,h,fun Q k u => v ⟨Q,k,u⟩⟩
termination_by nodes P

theorem fail (h : Covers c) (a : ¬ Realizes 1 (C c)) : ∃ P, Minimal c P := by
  apply Classical.byContradiction
  intro v
  apply a
  rw [Count.convertReal]
  intro p q
  refine ⟨fun e => ?_,preserves h⟩
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact Classical.byContradiction fun k => v (minimum ⟨p,q,k,l,r⟩)

theorem oneSide (m : Minimal c P) (k : nodes Q < nodes P) (ne : ¬ E p q) :
    ¬ From c p Q ∨ ¬ From c q Q := by
  by_cases h : From c p Q
  · apply Or.inr
    rintro ⟨v,b,r⟩
    obtain ⟨u,a,l⟩ := h
    obtain ⟨_,w,z,lt⟩ := TwoClasses.Return.encSmaller l r
    exact m.2 _ (Nat.lt_trans lt k)
      ⟨u,v,fun e => ne (transE a (transE e (flipE b))),w,z⟩
  · exact .inl h

variable (d : Search c s) (t : Tape c g) (j : Subrow g (rows d))

theorem missing (h : rows d X p) (l : Red X Q) (v : ¬ From c p Q) :
    ∃ i, Beta X (d.arg i) ∧ p = d.ans i := by
  rcases h with ⟨rfl,_⟩|k
  · exact (v ⟨_,Pins.refl _,l⟩).elim
  · exact k

def Witness (d : Search c s) (g : Rule) (P : Closed) :=
  ∃ X Y p q Q i, g X p ∧ g Y q ∧ Red X Q ∧ Red Y Q ∧ nodes Q < nodes P ∧
    ¬ E p q ∧ s.mem p ∧ s.mem q ∧ Beta X (Z c p) ∧ Beta Y (Z c q) ∧
    ¬ From c p Q ∧ Beta X (d.arg i) ∧ p = d.ans i

include t j in
theorem first (m : Minimal c P) : Witness d g P := by
  obtain ⟨_,_,ne,l,r⟩ := m.1
  obtain ⟨_,_,_,_,Q,u,v,x,y,k,e,a,b,z,w⟩ := suspect t (supply d) j l r ne
  rcases oneSide m k e with h|h
  · obtain ⟨_,i,o⟩ := missing d (j u) x h
    exact ⟨_,_,_,_,Q,_,u,v,x,y,k,e,a,b,z,w,h,i,o⟩
  · obtain ⟨_,i,o⟩ := missing d (j v) y h
    exact ⟨_,_,_,_,Q,_,v,u,y,x,k,fun a => e (flipE a),b,a,w,z,h,i,o⟩

include t j in
theorem test :
    ¬ Realizes 1 (C c) ↔ ∃ P, Witness d g P := by
  constructor
  · intro h
    obtain ⟨_,m⟩ := fail d.covers h
    exact ⟨_,first d t j m⟩
  · rintro ⟨_,_,_,p,q,_,_,_,_,l,r,_,n,_,_,x,y,_⟩ a
    exact n ((Count.convertReal.mp a p q).mp (recover
      (x.symm.trans ((l.sound.trans r.sound.symm).trans y))).1)

end FrontierResearch.AnchorRows.Support
