import FrontierResearch.RepresentedActions.TestPair

/-! A test for a simultaneous return. Its positive side checks only
    finitely many instances of a law on the data. -/
namespace FrontierResearch.RepresentedActions.Trial
open T Histories DeedBox.Missed TestPair
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open ZeroReturn.Probes (compose comp)
variable {S : Closed → Prop} {H R P Q X Y : Closed} {l : List Closed}
variable {u : Closed → Closed}

def Fixes (S : Closed → Prop) (Q : Closed) := ∀ X, S X → Beta (Q ·ₗ X) X

def Reach (S : Closed → Prop) (X : Closed) := ∃ Q, Fixes S Q ∧ S (Q ·ₗ X)

def Sends (S : Closed → Prop) (H : Closed) (l : List Closed) :=
  ∀ t ∈ l, ∀ X, S X → S (H ·ₗ t ·ₗ X)

def Selects (S : Closed → Prop) (H : Closed) (l : List Closed) (P : Closed) :=
  ∀ t ∈ l, S (P ·ₗ t) ∧ Beta (H ·ₗ t ·ₗ (P ·ₗ t)) (P ·ₗ t)

def Accept (S : Closed → Prop) (H : Closed) (l : List Closed)
    (R : Closed) (u : Closed → Closed) (Q : Closed) :=
  ∀ t ∈ l, S (Q ·ₗ u t) ∧
    Beta (Q ·ₗ (R ·ₗ (H ·ₗ t ·ₗ (Q ·ₗ u t)))) (H ·ₗ t ·ₗ (Q ·ₗ u t))

def Fail (S : Closed → Prop) (H : Closed) (l : List Closed)
    (R : Closed) (u : Closed → Closed) :=
  ∀ Q, ¬Accept S H l R u Q

theorem identity (S : Closed → Prop) : Fixes S ident := fun x _ => identFixed x

theorem fixedComp (a : Fixes S P) (b : Fixes S Q) : Fixes S (compose P Q) :=
  fun x h => (comp _ _ _).trans ((Beta.app .refl (b x h)).trans (a x h))

theorem moves {v : Closed → Closed} {T K : Closed}
    (s : ClosedUnder S) (e : Beta R T) (q : Beta Q K) (w : ∀ t, Beta (u t) (v t))
    (a : Accept S H l R u Q) : Accept S H l T v K := by
  intro t i
  obtain ⟨j,b⟩ := a t i
  have d := Beta.app q (w t)
  have z := Beta.app (Beta.refl (m := H ·ₗ t)) d
  exact ⟨s d j,(Beta.app q (Beta.app e z)).symm.trans (b.trans z)⟩

theorem success (s : ClosedUnder S) (h : Sends S H l) (r : Fixes S R)
    (g : ∀ t ∈ l, S (u t)) : Accept S H l R u ident := by
  intro t i
  have d := s (identFixed _).symm (g t i)
  exact ⟨d,(identFixed _).trans (r _ (h t i _ d))⟩

theorem transfer (s : ClosedUnder S) (f : Fail S H l R u) (P : Closed) :
    Fail S H l (compose P R) (fun t => P ·ₗ u t) := by
  intro Q v
  apply f (compose Q P)
  intro t i
  obtain ⟨j,b⟩ := v t i
  have d := (comp Q P (u t)).symm
  have z := Beta.app (Beta.refl (m := H ·ₗ t)) d
  exact ⟨s d j,(comp _ _ _).trans ((Beta.app .refl ((Beta.app .refl
    (Beta.app .refl z.symm)).trans (comp _ _ _).symm)).trans (b.trans z))⟩

noncomputable def swap (u : Closed → Closed) (i x t : Closed) : Closed := by
  classical
  exact if t = i then x else u t

def Good (S : Closed → Prop) (H : Closed) (l : List Closed)
    (R : Closed) (u : Closed → Closed) (i X : Closed) :=
  ∃ Q, Accept S H l R (swap u i X) Q

theorem swapMoves (u : Closed → Closed) (i : Closed) (e : Beta X Y) (t : Closed) :
    Beta (swap u i X t) (swap u i Y t) := by
  unfold swap
  split
  · exact e
  · exact .refl

theorem goodClosed (s : ClosedUnder S) (i : Closed) : ClosedUnder (Good S H l R u i) := by
  rintro _ _ e ⟨q,f⟩
  exact ⟨q,moves s .refl .refl (swapMoves _ _ e) f⟩

theorem goodSearch (s : ClosedUnder S) (v : Search S) (i : Closed) :
    Search (Good S H l R u i) := by
  apply existsRight (A := fun x q => Accept S H l R (swap u i x) q) _
    (fun _ _ _ e => moves s .refl e (fun _ => .refl))
  unfold Accept
  refine TestPair.each (ι := Closed) l (C := fun (t x q : Closed) => S (q ·ₗ swap u i x t) ∧
    Beta (q ·ₗ (R ·ₗ (H ·ₗ t ·ₗ (q ·ₗ swap u i x t)))) (H ·ₗ t ·ₗ (q ·ₗ swap u i x t))) ?_
  intro t
  have a : Code (fun x _ => swap u i x t) := by
    by_cases e : t = i
    · simp only [swap,if_pos e]
      exact TestPair.first
    · simp only [swap,if_neg e]
      exact lit _
  have d := TestPair.app second a
  have z := TestPair.app (lit (H ·ₗ t)) d
  exact both (run v d) (TestPair.eq (TestPair.app second (TestPair.app (lit R) z)) z)

end FrontierResearch.RepresentedActions.Trial
