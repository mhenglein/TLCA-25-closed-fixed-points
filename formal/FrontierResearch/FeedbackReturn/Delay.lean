import FrontierResearch.FeedbackReturn.Range

/-! A clock can have arbitrarily late first hits. For each bound, a whole
    tail of symmetric normal-coordinate starts misses the wide range. -/
namespace FrontierResearch.FeedbackReturn.Delay
open T Factor Slots Projection SwapLabels Orbit Range
local infixl:70 " ·ₗ " => T.app

open Injective (box project)
variable {J X Y : Closed} {seq : Nat → Closed} {i j k : Nat}

theorem notId (s : Slot X) : ¬ Beta X ident := by
  obtain ⟨a,b,e⟩ := s
  intro f
  obtain ⟨_,l,r⟩ := churchRosser.mp (e.symm.trans f)
  have n : Rigid ident := normalRigid (by rfl)
  cases n.eq r
  obtain ⟨_,_,_,_,c⟩ := (Shape.raw a b).follow l
  cases PairedReturn.Read.noNormal c

theorem periodic (h : Clock J seq) (p : Beta (run J (i+1) X) X) : Wide J X := by
  have cycles (k : Nat) : Beta (run J ((i+1)*k) X) X := by
    induction k with
    | zero => exact .refl
    | succ n a =>
      rw [Nat.mul_succ,plus]
      exact (runCongr _ _ a).trans p
  obtain ⟨k,w⟩ := allReach h X
  have e := cycles k
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm,plus] at e
  exact w.move (e.symm.trans (w.stays h _))

theorem repeatWide (h : Clock J seq) (l : i < j) (e : Beta (run J i X) (run J j X)) :
    Wide J (run J i X) := by
  apply periodic (i := j-i-1) h
  rw [← plus,show i+(j-i-1+1) = j by omega]
  exact e.symm

theorem initial (x : Start X) (e : Beta (call J ·ₗ X) (call J ·ₗ Y)) :
    ∃ m, Beta (run J m X) Y := by
  rcases kernel.mp e with a|⟨_|k,b⟩
  · exact a
  · exact ⟨0,b.symm⟩
  · exact (x _ _ _ _ b.symm).elim

theorem meet (h : Clock J seq) (x : Start X) (w : ¬ Wide J (run J k X))
    (e : Beta (run J k X) (run J (i+1) Y)) :
    i < k ∧ Beta (call J ·ₗ X) (call J ·ₗ Y) := by
  have d := (advances J X k).sound.trans
    ((Beta.app .refl e).trans (advances J Y (i+1)).sound.symm)
  obtain ⟨m,t⟩ := initial x d
  have p := e.trans (runCongr _ _ t.symm)
  rw [← plus] at p
  exact ⟨Nat.lt_of_not_ge (fun a => w (repeatWide h (by omega) p)),d⟩

def base (i : Nat) : Closed := enc (witness i) (witness i)

theorem startTag (i : Nat) (b : Closed) : Start (enc (witness i) b) :=
  fun _ _ _ _ f => TwoClasses.Data.pairNotWitness _ _ i (recover f).1.symm

theorem startBase (i : Nat) : Start (base i) := startTag _ _

theorem separate (J : Closed) (e : Beta (call J ·ₗ base i) (call J ·ₗ base j)) : i = j :=
  witnessDistinct _ _ (recover ((starts (startBase i) (startBase j)).mp e)).1

theorem tailOne (J Y : Closed) :
    ∃ m, ∀ j : Nat, m ≤ j → ¬ Beta (call J ·ₗ base j) (call J ·ₗ Y) := by
  by_cases a : ∃ i, Beta (call J ·ₗ base i) (call J ·ₗ Y)
  · obtain ⟨i,e⟩ := a
    refine ⟨i+1,fun j l t => ?_⟩
    have := separate J (t.trans e.symm)
    omega
  exact ⟨0,fun j _ t => a ⟨j,t⟩⟩

theorem tailAll (J : Closed) (seq : Nat → Closed) (n : Nat) :
    ∃ m, ∀ j : Nat, m ≤ j → ∀ i : Nat, i < n →
      ¬ Beta (call J ·ₗ base j) (call J ·ₗ seq i) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ l => by omega⟩
  | succ n ih =>
    obtain ⟨k,f⟩ := ih
    obtain ⟨m,g⟩ := tailOne J (seq n)
    refine ⟨max k m,fun j l i u => ?_⟩
    by_cases t : i = n
    · subst i; exact g _ (by omega)
    exact f _ (by omega) _ (by omega)

theorem symmetric (J : Closed) (j k : Nat) : Fixed L (run J k (base j)) :=
  (commRun (show Slot (base j) from ⟨_,_,.refl⟩) J k).symm.trans
    (runCongr _ _ (fixedControl _))

theorem hitDue (h : Clock J seq) (w : ¬ Wide J (run J k (base j)))
    (v : Wide J (run J (k+1) (base j))) :
    ∃ i, i < k ∧ Beta (call J ·ₗ base j) (call J ·ₗ seq i) := by
  obtain ⟨_,_,e⟩ := v
  have s : Slot (run J k (base j)) := slotRun ⟨_,_,.refl⟩ _ _
  have d := (project (recover e).1).2
  rcases (h.hit _).mp d with d|d|⟨i,d|d⟩
  · exact (notId s d).elim
  · exact (w d).elim
  · exact ⟨i,meet h (startBase j) w d⟩
  · have u : Slot (run J (i+1) (seq i)) := slotStep _ _
    exact ⟨i,meet h (startBase j) w
      ((symmetric J j k).symm.trans ((Beta.app .refl d).trans u.turn.2))⟩

theorem early (h : Clock J seq) (w : Wide J (run J k (base j))) :
    ∃ i, i+2 ≤ k ∧ Beta (call J ·ₗ base j) (call J ·ₗ seq i) := by
  induction k with
  | zero =>
    obtain ⟨_,_,e⟩ := w
    exact (startBase j _ _ _ _ e).elim
  | succ k ih =>
    by_cases p : Wide J (run J k (base j))
    · obtain ⟨i,l,e⟩ := ih p
      exact ⟨i,by omega,e⟩
    obtain ⟨i,l,e⟩ := hitDue h p w
    exact ⟨i,by omega,e⟩

theorem unbounded (h : Clock J seq) (n : Nat) :
    ∃ m, ∀ j : Nat, m ≤ j → ∀ k : Nat, k ≤ n → ¬ Wide J (run J k (base j)) := by
  obtain ⟨m,t⟩ := tailAll J seq n
  refine ⟨m,fun j l k f w => ?_⟩
  obtain ⟨i,c,e⟩ := early h w
  exact t j l i (by omega) e

end FrontierResearch.FeedbackReturn.Delay
