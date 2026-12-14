import FrontierResearch.RotatingSeeds.Shell

/-! A recent mark at a selected position cannot have come from
a proper part of an inserted argument. -/
namespace FrontierResearch.RotatingSeeds.Origin
open Shell Tree Tracks
set_option autoImplicit false
variable {A : Type} {c t n k r : Nat} {p q : Tree A}
  {m : Tree (Option Nat)} {v : Nat → Tree Unit} {z : Tree Unit}

theorem root (h : prior c t p) : old c t (top p 0) := by
  cases p with
  | lam => exact h
  | var | app => simp [old,top,padding]

theorem inherited (d : prior c t p) (l : find k r p = some q) : old c t (top q 0) := by
  induction k generalizing p with
  | zero =>
    cases Option.some.inj l
    exact root d
  | succ k ih =>
    cases p with
    | var | lam => cases l
    | app u w =>
      rw [find] at l
      split at l
      · cases Option.some.inj l
        exact root d.2
      · exact ih d.1 l

def Copy (c t n : Nat) (v : Nat → Tree Unit) (m : Tree (Option Nat))
    (k r : Nat) (z : Tree Unit) :=
  ∃ j, 1 ≤ j ∧ j ≤ n ∧ Spine.slot k r (plain m) = some (.var (some j)) ∧
    (∃ u, plain (v j) = .lam u) ∧ top z 0 = newAt c t j ∧
    ∀ i, top z (i+1) = top (v j) i

theorem atRoot (b : valid n m) (h : prior c t m)
    (f : ¬ old c t (top (fill c t v m) 0)) :
    Copy c t n v m 0 r (fill c t v m) := by
  cases m with
  | lam => exact (f h).elim
  | app => exact (f (by simp [old,top,fill,padding])).elim
  | var x =>
    cases x with
    | none => exact (f (by simp [old,top,fill,padding])).elim
    | some j =>
      refine ⟨j,b.1,b.2,rfl,?_⟩
      cases a : v j with
      | var | app => simp [fill,a,mark,top,padding,old] at f
      | lam l q => rw [fill,a]; exact ⟨⟨_,rfl⟩,rfl,fun _ => rfl⟩

theorem through (b : valid n m) (h : prior c t m)
    (d : ∀ j, 1 ≤ j → j ≤ n → prior c t (v j))
    (e : find k r (fill c t v m) = some z) (f : ¬ old c t (top z 0)) :
    Copy c t n v m k r z := by
  induction k generalizing m with
  | zero =>
    cases Option.some.inj e
    exact atRoot b h f
  | succ k ih =>
    cases m with
    | lam => cases e
    | var x =>
      cases x with
      | none => cases e
      | some j =>
        have g := d j b.1 b.2
        rw [fill] at e
        cases a : v j with
        | var | lam => rw [a] at e; cases e
        | app l u =>
          simp only [a,mark] at e
          rw [a] at g
          exact (f (inherited g e)).elim
    | app l u =>
      rw [fill,find] at e
      split at e
      next er =>
        cases Option.some.inj e
        obtain ⟨j,i,a,s,g⟩ := atRoot (v := v) (r := r) b.2 h.2 f
        exact ⟨j,i,a,by rw [plain,Spine.slot,if_pos er]; exact s,g⟩
      next er =>
        obtain ⟨j,i,a,s,g⟩ := ih b.1 h.1 e
        exact ⟨j,i,a,by rw [plain,Spine.slot,if_neg er]; exact s,g⟩

theorem output {v' : Nat → Tree Unit} (b : valid n m) (h : prior c t m)
    (d : ∀ j, 1 ≤ j → j ≤ n → prior c t (v j))
    (e : fill c t v m = app (var ()) (row v' n)) (a : r ≤ n)
    (f : ¬ old c t (top (v' r) 0)) :
    ∃ p q, plain m = T.app p (plain q) ∧ Copy c t n v q n r (v' r) := by
  cases m with
  | lam => cases e
  | var x =>
    cases x with
    | none => cases e
    | some j =>
      have g := d j b.1 b.2
      rw [fill] at e
      cases h1 : v j with
      | var | lam => rw [h1] at e; cases e
      | app l u =>
        simp only [h1,mark] at e
        rw [h1] at g
        obtain ⟨rfl,rfl⟩ := Tree.app.inj e
        exact (f (inherited g.2 (Shell.read v' a))).elim
  | app l u =>
    rw [fill] at e
    refine ⟨_,u,rfl,through b.2 h.2 d ?_ f⟩
    rw [(Tree.app.inj e).2]
    exact Shell.read v' a

end FrontierResearch.RotatingSeeds.Origin
