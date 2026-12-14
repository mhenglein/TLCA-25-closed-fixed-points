import FrontierResearch.GuardedOccurrences.Change
import FrontierResearch.DuplicationGroups.Calls

/-! Reach exact closed subterms outside arguments of C, even after changing
    the starting term by agreement. The argument of the padding is visible
    before its erasing redex is contracted. -/
namespace FrontierResearch.GuardedOccurrences.Copies
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Basic Cut Exterior Separation Change Generator FiniteSections.Live
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

variable {D V Z : Closed} {c : T Unit}

inductive Outside (C D : Closed) : {A : Type} → T A → Prop where
  | here {A : Type} : Outside C D (closedIn D : T A)
  | left {A : Type} {l r : T A} : Outside C D l → Outside C D (l ·ₗ r)
  | right {A : Type} {l r : T A} : l ≠ closedIn C → Outside C D r → Outside C D (l ·ₗ r)
  | under {A : Type} {u : T (Option A)} : Outside C D u → Outside C D (lam u)

def Prints (C D : Closed) (m : T A) := ∃ n, Red m n ∧ Outside C D n

theorem Outside.rename (h : Outside C D m) (f : A → B) : Outside C D (ren f m) := by
  induction h generalizing B with
  | here => rw [closedRen]; exact .here
  | left _ ih => exact .left (ih f)
  | right d _ ih =>
    exact .right (fun k => d (DuplicationGroups.Calls.reflectClosed k)) (ih f)
  | under _ ih => exact .under (ih _)

theorem Prints.renamed (h : Prints C D m) (f : A → B) : Prints C D (ren f m) := by
  obtain ⟨_,r,p⟩ := h
  exact ⟨_,renameRed r f,p.rename f⟩

theorem Prints.back (h : Prints C D n) (r : Red m n) : Prints C D m := by
  obtain ⟨_,u,p⟩ := h
  exact ⟨_,r.trans u,p⟩

theorem Prints.left (h : Prints C D m) : Prints C D (m ·ₗ n) := by
  obtain ⟨_,u,p⟩ := h
  exact ⟨_,u.app .refl,.left p⟩

theorem Prints.right (h : Prints C D n) (d : m ≠ closedIn C) : Prints C D (m ·ₗ n) := by
  obtain ⟨_,u,p⟩ := h
  exact ⟨_,Red.app .refl u,.right d p⟩

theorem Prints.under {b : T (Option A)} (h : Prints C D b) : Prints C D (lam b) := by
  obtain ⟨_,u,p⟩ := h
  exact ⟨_,u.lam,.under p⟩

theorem padded (g : Guard C) (F D : Closed) (i : Nat) :
    Prints C D (seed (compile (pad F D)) i : Closed) := by
  let e := compile (pad F D)
  apply Prints.back _ (seedRed e i)
  apply Prints.under
  apply Prints.renamed
  apply Prints.under
  apply Prints.right _ (by obtain ⟨_,_,rfl⟩ := g.app; intro h; cases h)
  apply Prints.renamed
  apply Prints.back _ (Red.app (Red.app (loopRed e i) .refl) .refl)
  apply Prints.back _ (readPackRed (pad F D) _)
  have s : Outside C D D := by
    have a : Outside C D (closedIn D : Closed) := .here
    rwa [closedSelf] at a
  exact ⟨_,.refl,.left (.right g.notLam s)⟩

theorem missing (w : Prints C D (seed e i : Closed)) (h : ¬ Prints C D m) :
    Clear C e i m := by
  induction m with
  | var => trivial
  | lam _ ih => exact ih (fun a => h a.under)
  | app t _ l r =>
    refine ⟨fun eq => h ?_,l (fun a => h a.left),?_⟩
    · rw [eq,← seedRen e i (Empty.elim : Empty → _)]
      exact w.renamed _
    · by_cases d : t = closedIn C
      · exact .inl d
      · exact .inr (r (fun a => h (a.right d)))

theorem omitOne (g : Guard C) (F : Closed) (h : ¬ Prints C D V) (i : Nat) :
    Avoid C (compile (pad F D)) i V :=
  fun _ r => ⟨_,.refl,missing (padded g F D i) (fun a => h (a.back r))⟩

theorem all (fin : ¬ Infinite F) (g : Guard C) (p : twiceDeep F X)
    (a : deep F Y) (b : deep F Z) (d : ¬ Agree C (useAt c Y) (useAt c Z))
    (v : Agree C V (useAt c X)) (D : Closed) : Prints C D V := by
  apply Classical.byContradiction
  intro h
  have s := avoidAgree g v (omitOne g F h 0)
  have u {R : Closed} (t : deep F R) : deep (pad F D) R := by
    intro n
    obtain ⟨x,r⟩ := t n
    exact ⟨x,(itCongr (constApply F D) n .refl).trans r⟩
  obtain ⟨f,l,r⟩ := separate g (changeF (constApply F D).symm p) s (u a) (u b) d
  exact fin ⟨f,fun i => unpadFixed (l i),r⟩

theorem onFixed (fin : ¬ Infinite F) (g : Guard C) (x : Fixed F X) (y : Fixed F Y)
    (d : ¬ Agree C X Y) (v : Agree C V X) (D : Closed) : Prints C D V :=
  all (c := var ()) fin g (periodDeep ⟨0,x⟩) (fun k => ⟨_,fixedIter x k⟩)
    (fun k => ⟨_,fixedIter y k⟩) d v D

end FrontierResearch.GuardedOccurrences.Copies
