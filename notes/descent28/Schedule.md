# Schedule · Lean input

28 December 2026 · [ordinary argument](../../reviews/descent28/README.md) · [axioms](../../results/descent28/Index.txt)

Appended to Compass for this test. Schedule.menu and Schedule.conflict exhibit the two contracts and the exact failure criterion from indexed literal jobs, allowing suppression by conversion evidence. The uniform numerical generator is a separate ordinary argument.

SHA-256 `a14ec04a8b524ad0325f5653c58bb1c3f2ad0126db06fc089ae72dc703e89dd8`

```lean
/- Test the objection about names vs proof records by constructing both
   structures from literal indexed jobs. The omission policy only. -/
namespace TwoCommands
open FrontierResearch T Stages LiteralReturn Recurrence RepresentedActions.Tags
open Injective (boxCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Stages.Data} {X Y : Closed}

inductive Job (c : Stages.Data) : Closed → Prop where
  | skip : Job c b
  | left {Y : Closed} : Row c (A c) Y → Job c (pairTag (A c) Y)
  | right {Y : Closed} : Row c (B c) Y → Job c (pairTag (B c) Y)

def literal (c : Stages.Data) (jobs : Nat → Closed) :
    LiteralReturn.Address → Closed
  | (0,false) => pairTag (A c) (A c)
  | (0,true) => a
  | (_+1,true) => b
  | (1,false) => pairTag (A c) (B c)
  | (2,false) => pairTag (B c) (B c)
  | (n+3,false) => jobs n

structure Schedule (c : Stages.Data) where
  jobs : Nat → Closed
  valid : ∀ i, Job c (jobs i)
  number : ∀ {i j}, Beta (last c i) (last c j) → i = j
  builds : ∀ i, Dispatch.Builds c i (literal c jobs i)
  left : ∀ {Y}, Row c (A c) Y → Beta Y (A c) ∨ ∃ i, Beta (pairTag (A c) Y) (jobs i)
  right : ∀ {Y}, Row c (B c) Y → ∃ i, Beta (pairTag (B c) Y) (jobs i)

namespace Schedule
variable (s : Schedule c)

def Hit (x : Closed) := Row c (A c) x ∧ ∃ i, s.jobs i = pairTag (A c) x

noncomputable def paint (c : Stages.Data) (X : Closed) : Bool := by
  classical
  exact decide (X = a ∨ ∃ d, X = program c (0,d))

include s
theorem pigment (n : Nat) (d : Bool) : paint c (program c (n,d)) = decide (n = 0) := by
  classical
  have t : (program c (n,d) = a ∨ ∃ j, program c (n,d) = program c (0,j)) ↔ n = 0 := by
    constructor
    · rintro (q | ⟨j,q⟩)
      · cases q
      · obtain ⟨_,u⟩ := app.inj q
        have e := s.number (i := (n,d)) (j := (0,j)) (u ▸ Beta.refl)
        exact (Prod.mk.inj e).1
    · rintro rfl
      exact .inr ⟨d,rfl⟩
  simp only [paint,t]

theorem stamped (i : LiteralReturn.Address) :
    Paint c (Hit s) (literal c s.jobs i) (paint c (program c i)) := by
  obtain ⟨k,d⟩ := i
  rw [pigment s]
  cases k with
  | zero => cases d; exact .aa; exact .special
  | succ k =>
    cases d with
    | true => exact .other
    | false =>
      cases k with
      | zero => exact .ab
      | succ k =>
        cases k with
        | zero => exact .right _
        | succ k =>
          change Paint c (Hit s) (s.jobs k) false
          generalize h : s.jobs k = v
          have g := s.valid k
          rw [h] at g
          cases g with
          | skip => exact .other
          | left u => exact .left ⟨u,k,h⟩
          | right _ => exact .right _

noncomputable def tape : Tape c (Hit s) where
  color := paint c
  start := by simp [paint]
  stop := by
    have d : b ≠ a := by intro h; cases h
    have v : ∀ j, b ≠ program c (0,j) := by intro j h; cases h
    simp [paint,d,v]
  number := s.number
  pairs k := (pigment s k false).trans (pigment s k true).symm
  print := literal c s.jobs
  stamp := s.stamped
  builds := s.builds

theorem atLevel (k : Nat) : Listed c (literal c s.jobs (k,false)) (literal c s.jobs (k,true)) :=
  ⟨k,(Dispatch.reaches (s.builds (k,false))).sound.symm,
     (Dispatch.reaches (s.builds (k,true))).sound.symm⟩

theorem default (i : Nat) (e : Beta X (s.jobs i)) : Listed c X b := by
  obtain ⟨k,u,v⟩ := s.atLevel (i+3)
  exact ⟨k,e.trans u,v⟩

theorem exposed (k : Nat) : Slot c (literal c s.jobs (k,false)) ∧ Slot c (literal c s.jobs (k,true)) := by
  have sb : Slot c b := .inl ⟨_,.refl⟩
  cases k with
  | zero => exact ⟨.inr ⟨_,_,.refl,.aa⟩,.inl ⟨_,.refl⟩⟩
  | succ k =>
    refine ⟨?_,sb⟩
    cases k with
    | zero => exact .inr ⟨_,_,.refl,.ab⟩
    | succ k =>
      cases k with
      | zero => exact .inr ⟨_,_,.refl,.bb⟩
      | succ k =>
        change Slot c (s.jobs k)
        generalize h : s.jobs k = v
        have q := s.valid k
        rw [h] at q
        cases q with
        | skip => exact sb
        | left u => exact .inr ⟨_,_,.refl,.left u⟩
        | right u => exact .inr ⟨_,_,.refl,.right u⟩

theorem menu : Menu c where
  aa := s.atLevel 0
  ab := s.atLevel 1
  bb := s.atLevel 2
  first := by
    intro Y g
    rcases s.left g with e | ⟨i,e⟩
    · obtain ⟨k,u,v⟩ := s.atLevel 0
      exact .inl ⟨k,(boxCongr (boxCongr .refl e) .refl).trans u,v⟩
    · exact .inr (s.default i e)
  second := by
    intro Y g
    obtain ⟨i,e⟩ := s.right g
    exact s.default i e
  clean := by
    intro k
    obtain ⟨u,v⟩ := s.exposed k
    exact ⟨carry (Dispatch.reaches (s.builds (k,false))).sound u,
           carry (Dispatch.reaches (s.builds (k,true))).sound v⟩

theorem label (p : Hit s X) : Beta X (B c) := by
  obtain ⟨r,i,e⟩ := p
  exact r.symm.trans (realize (s.default i (e ▸ Beta.refl)))

theorem conflict : Beta (A c) (B c) ↔ ∃ x, Hit s x ∧ Beta (A c) x :=
  exactTest s.tape s.label

end Schedule
end TwoCommands
#print axioms TwoCommands.Schedule.menu
#print axioms TwoCommands.Schedule.conflict
```
