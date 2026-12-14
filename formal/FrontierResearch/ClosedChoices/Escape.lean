import FrontierResearch.ClosedChoices.List
import FrontierResearch.DuplicationGroups.Unary

/-! The unlisted family avoids every specialization of a productive
    unary spine, even ones without a certificate at either test. -/
namespace FrontierResearch.ClosedChoices.Escape
open T WeakHead Stages Choices BohmView Recurrence Peel DuplicationGroups.Unary
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C X Y Z R : Closed} {p q : Stages.Body}

open Canonical (outer inner expose box escape escapeFixed boxJoin dualOut)
open ClosedChoices.List (Covers tied)
variable {m c : Stages.Data} {i j : Nat}

theorem stream (h : Both p) : Productive p := by
  intro i
  induction i generalizing p with
  | zero => exact ⟨_,.refl,.skip⟩
  | succ i ih =>
    obtain ⟨q,w,t⟩ := Peel.peel h
    obtain ⟨_,r,v⟩ := ih t
    exact ⟨_,w.red.trans (.app .refl r),.ap (.sym _) .sym v⟩

theorem unfoldOnce (h : Productive p) :
    ∃ q, Path p (fresh ·ₗ q) ∧ Productive q := by
  obtain ⟨_,r⟩ := appears h
  obtain ⟨_,w,d⟩ := factor r
  cases d with
  | app a _ =>
    cases a
    exact ⟨_,w,DuplicationGroups.Unary.peel (fun i => Observes.beta (h i) w.red.sound)⟩

/-- Include the head paths taken by the enumeration program. -/
def From (C X : Closed) :=
  ∃ p : Body, Productive p ∧ Path X (sub (plug C) p)

theorem called (u : Pass Y) (w : Path X (Y ·ₗ C)) : From C X := by
  refine ⟨call Y,stream (toBody u),?_⟩
  simpa only [call,sub,cancel,fresh,plug] using w

theorem step (h : From C X) : ∃ Z, From C Z ∧ Path X (C ·ₗ Z) := by
  obtain ⟨p,b,l⟩ := h
  obtain ⟨q,w,t⟩ := unfoldOnce b
  exact ⟨_,⟨q,t,.refl⟩,l.trans (Canonical.pathSub w (plug C))⟩

theorem first (a : Covers m) (k : Nat) :
    From (outer (tied m)) (entry (tied m) k) :=
  called (a.1 k) (List.first m k)

theorem partner (a : Covers m) (k : Nat) :
    From (outer (tied m)) (twice (tied m) k) :=
  called (stable (a.2.1 k).symm (a.1 0)) (List.partner m k)

def Rival (c : Stages.Data) (i : Nat) (X : Closed) :=
  (∃ j, i ≠ j ∧ X = escape c j) ∨ From (outer c) X

theorem exposeBoth (h : Rival c i X) (l : Red (escape c i) R) (r : Red X R) :
    ∃ Y P, Rival c i Y ∧ Red (inner c (escape c i)) P ∧ Red (inner c Y) P ∧
      nodes P < nodes R := by
  rcases h with ⟨j,ne,rfl⟩ | d
  · obtain ⟨P,u,v,t⟩ := boxJoin l r
    obtain ⟨a,b⟩ := Shorten.both ne u v
    rw [dualOut] at a b
    exact ⟨_,P,.inl ⟨_,ne,rfl⟩,a,b,t⟩
  obtain ⟨Z,k,w⟩ := step d
  obtain ⟨_,rfl,_⟩ := Shorten.binder l
  have q := Canonical.through (w.trans (.step (expose c Z) .refl)) r
  obtain ⟨P,u,v,t⟩ := boxJoin l q
  rcases Shorten.casesState u with ⟨_,e⟩ | a
  · obtain ⟨_,f,_⟩ := Shorten.binder v
    cases e.symm.trans f
  rw [dualOut] at a
  exact ⟨Z,P,.inr k,a,v,t⟩

/-- The raw links have applications at both ends. The escape
    is an abstraction, so leaving it needs a strict join. -/
theorem shorter (a : Covers m) (h : Rival (tied m) i Z)
    (l : Red (inner (tied m) (escape (tied m) i)) R) (r : Red (inner (tied m) Z) R) :
    ∃ Y P, Rival (tied m) i Y ∧ Red (escape (tied m) i) P ∧ Red Y P ∧
      nodes P < nodes R := by
  let c := tied m
  let x := escape c i
  have classify {W} (v : Links.Vertex c x Z W) : W = x ∨ Rival c i W := by
    cases v with
    | start => exact .inl rfl
    | stop => exact .inr h
    | first k => exact .inr (.inr (first a k))
    | second k => exact .inr (.inr (partner a k))
  have ne : Z ≠ x := by
    rintro rfl
    rcases h with ⟨j,n,e⟩|b
    · exact Canonical.apart (.tag n) e.symm
    obtain ⟨_,_,v⟩ := step b
    unfold x escape box at v
    cases v with | step k => cases k
  apply Classical.byContradiction
  intro no
  have stay {M N} (p : Links.Chain c x Z (nodes R) M N) : M = x ↔ N = x := by
    induction p with
    | refl => rfl
    | link => exact iff_of_false (by intro e; unfold x escape box at e; cases e) (by intro e; unfold x escape box at e; cases e)
    | join u v k g t =>
      constructor
      · rintro rfl
        exact (classify v).resolve_right fun d => no ⟨_,_,d,k,g,t⟩
      · rintro rfl
        exact (classify u).resolve_right fun d => no ⟨_,_,d,g,k,t⟩
    | symm _ w => exact w.symm
    | trans _ _ b d => exact b.trans d
  exact ne ((stay (Links.extract l r)).mp rfl)

theorem disjoint {X R : Closed} (a : Covers m) (h : Rival (tied m) i X)
    (l : Red (escape (tied m) i) R) (r : Red X R) : False := by
  obtain ⟨_,_,d,u,v,t⟩ := exposeBoth h l r
  obtain ⟨_,_,g,b,k,w⟩ := shorter a d u v
  exact disjoint a g b k
termination_by nodes R
decreasing_by exact Nat.lt_trans w t

theorem unequal (a : Covers m) (h : Rival (tied m) i X) :
    ¬ Beta (escape (tied m) i) X := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact disjoint a h l r

theorem distinct (a : Covers m) (i j : Nat)
    (e : Beta (escape (tied m) i) (escape (tied m) j)) : i = j :=
  Classical.byContradiction fun d => unequal a (.inl ⟨_,d,rfl⟩) e

end FrontierResearch.ClosedChoices.Escape
