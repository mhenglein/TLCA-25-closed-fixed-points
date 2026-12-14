import FrontierResearch.ExceptionalRow.Filter

/-! A sufficient condition with no upper bound on any row and no prior inequation involving the tester. -/
namespace FrontierResearch.ExceptionalRow.Count
open T RawChange.Ground CongruenceFeedback _root_.FrontierResearch.CongruenceFeedback.Guard RepresentedActions TestPair Test Gate Filter
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Spectrum (Two Rows chain every fixedCongr)
variable {a b J B : Closed}

def keep (a b y x : Closed) := Beta x b ∨ (Beta x a ∧ Beta y a)

theorem searchKeep (a b : Closed) : Find (keep a b) :=
  Alarm.union (TestPair.eq second (lit b))
    (both (TestPair.eq second (lit a)) (TestPair.eq first (lit a)))

theorem stableKeep (a b : Closed) : Stable (keep a b) :=
  fun e f h => h.imp (fun p => f.symm.trans p) (fun s => ⟨f.symm.trans s.1,e.symm.trans s.2⟩)

theorem rows (h : Good J) (r : Off F (key J) b)
    (l : Fixed (F ·ₗ key J) a) (m : Fixed (F ·ₗ key J) b) (d : ¬ Beta a b) :
    ∃ Q, Rows Q a b := by
  obtain ⟨Q,e⟩ := Filter.filter h r (searchKeep a b) (stableKeep a b) (fun _ => .inl .refl)
  refine ⟨Q,⟨d,fun x => ?_⟩,fun x => ?_⟩
  · rw [e]
    constructor
    · rintro ⟨u|⟨u,_⟩,_⟩
      · exact .inr u
      · exact .inl u
    · rintro (u|u)
      · exact ⟨.inr ⟨u,.refl⟩,(fixedCongr .refl u).mpr l⟩
      · exact ⟨.inl u,(fixedCongr .refl u).mpr m⟩
  · rw [e]
    exact ⟨fun z => z.1.elim id (fun u => (d u.2.symm).elim),
      fun u => ⟨.inl u,(fixedCongr .refl u).mpr m⟩⟩

def Counts := ∀ n : Nat, ∃ G, Projection.Exactly (Fixed G) (n+1)

theorem spectrum (h : Good J) (r : Off F (key J) b)
    (l : Fixed (F ·ₗ key J) a) (m : Fixed (F ·ₗ key J) b) (d : ¬ Beta a b) :
    Counts := by
  obtain ⟨Q,t⟩ := rows h r l m d
  exact fun n => ⟨chain Q n ·ₗ a,every t n⟩

theorem conditional :
    ∃ K : Closed, ∀ F a b : Closed, Off F K b →
      Fixed (F ·ₗ K) a → Fixed (F ·ₗ K) b → ¬ Beta a b →
      (∃ Q, Rows Q a b) ∧ Counts := by
  obtain ⟨J,h⟩ := obtainGood
  exact ⟨key J,fun _ _ _ r l m d => ⟨rows h r l m d,spectrum h r l m d⟩⟩

end FrontierResearch.ExceptionalRow.Count
