import FrontierResearch.ChoiceOrbits.Rows

/-! Transfers from equations in the extended congruence back to
    inequalities in pure beta. Each use can choose its own operator. -/
namespace FrontierResearch.ChoiceOrbits.Separation
open T Histories Equations RawChange.Ground Rows
open Injective (it itCongr box fst snd fstBox sndBox subBox boxCongr Periodic periodicCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G A B X Y a b x y u v : Closed} {P : TailAssignments.Test} {s : Nat → Closed}

open TailAssignments (Table)
variable {z : Table} {r : Rel} {H K : Closed} {i j m n : Nat}

theorem shifted (h : Periodic F a) : Periodic F (F ·ₗ a) := by
  obtain ⟨l,e⟩ := h
  refine ⟨l,?_⟩
  rw [ClosedChoices.Orbit.liftStep]
  exact .app .refl e

theorem place (h : Periodic F a) (j : Nat) : ∃ w, Cycle F w ∧ Beta (w j) a := by
  induction j with
  | zero =>
    obtain ⟨w,v,p,t⟩ := PeriodicRows.phase h 0
    exact ⟨w,⟨v,p⟩,t⟩
  | succ _ ih =>
    obtain ⟨w,c,d⟩ := ih
    let v : Nat → Closed := fun j => Nat.casesOn (motive := fun _ => Closed) j (F ·ₗ w 0) w
    refine ⟨v,⟨?_,?_⟩,d⟩
    · intro j
      cases j with | zero => exact .refl | succ j => exact c.1 j
    intro j
    cases j with | zero => exact shifted (c.2 0) | succ j => exact c.2 j

/-- A single observation cannot return one protected output while
    an allowed assignment for that input returns the other. -/
theorem forbid (g : Safe z r) (d : r A B) (p : Periodic F x)
    (l : Beta (H ·ₗ (z i j ·ₗ F)) A) (b : Beta (H ·ₗ x) B) : False := by
  obtain ⟨w,c,h⟩ := place p j
  apply g (fun _ => F) (fun _ => w) (fun _ => c) _ _ d
  exact along (generated _) (context (generated _) H (.add ⟨i,j,rfl,rfl⟩)) l
    ((Beta.app .refl h).trans b)

/-- The two observers need only hit the indicated values somewhere
    on their periodic inputs. Their operators can differ. -/
theorem apart (g : Safe z r) (d : r A B) (ij : i ≠ j)
    (p : Periodic F x) (q : Periodic G y) (l : Beta (H ·ₗ x) A) (b : Beta (K ·ₗ y) B) :
    ¬ Beta (H ·ₗ (z i m ·ₗ F)) (K ·ₗ (z j n ·ₗ G)) := by
  obtain ⟨u,c,h⟩ := place p m
  obtain ⟨v,k,t⟩ := place q n
  let f := fun a => if a = i then F else G
  let w := fun a => if a = i then u else v
  have ok (a) : Cycle (f a) (w a) := by
    unfold f w
    split
    · exact c
    · exact k
  let E := Gen (assign z f w)
  have left : E (H ·ₗ (z i m ·ₗ F)) A := by
    apply Gen.chain _ (.base ((Beta.app .refl h).trans l))
    exact context (generated _) H (.add ⟨i,m,by simp [f],by simp [w]⟩)
  have right : E (K ·ₗ (z j n ·ₗ G)) B := by
    apply Gen.chain _ (.base ((Beta.app .refl t).trans b))
    exact context (generated _) K (.add ⟨j,n,by simp [f,Ne.symm ij],by simp [w,Ne.symm ij]⟩)
  intro e
  exact g f w ok A B d (.chain (.flip left) (.chain (.base e) right))

theorem iterated {g : Rel} (h : Gen g x y) (F : Closed) (n : Nat) :
    Gen g (it F n x) (it F n y) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .apply (.base .refl) ih

/-- One actual observer output and one output after an assignment.
    Both need only settle, and the delays can be different. -/
theorem settled (g : Safe z (Different F)) (p : Periodic G x)
    (l : Beta (it F m (H ·ₗ (z i j ·ₗ G))) A)
    (b : Beta (it F n (H ·ₗ x)) B) (a₀ : Fixed F A) (b₀ : Fixed F B) :
    Beta A B := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨w,c,h⟩ := place p j
  have u : Beta (it F (m+n) (H ·ₗ (z i j ·ₗ G))) A := by
    rw [Injective.itAdd]
    exact (itCongr .refl _ l).trans (Tail.fixedIter a₀ _)
  have v : Beta (it F (m+n) (H ·ₗ w j)) B := by
    rw [Nat.add_comm,Injective.itAdd]
    exact (itCongr .refl _ ((itCongr .refl _ (.app .refl h)).trans b)).trans (Tail.fixedIter b₀ _)
  apply g (fun _ => G) (fun _ => w) (fun _ => c) A B ⟨a₀,b₀,ne⟩
  exact along (generated _) (iterated (context (generated _) H (.add ⟨i,j,rfl,rfl⟩)) F _) u v

theorem gap (g : Safe z (Different F)) (p : Periodic G x) (q : Periodic G y)
    (a : Fixed F (H ·ₗ x)) (b : Fixed F (H ·ₗ y)) (d : ¬ Beta (H ·ₗ x) (H ·ₗ y)) :
    ¬ Ends F (H ·ₗ (z i j ·ₗ G)) := by
  intro e
  obtain ⟨k,w⟩ := (endsIff _ _).mp e
  have r := settled (i := i) (j := j) (H := H) (m := k) (n := 0) g p .refl .refl w a
  have t := settled (i := i) (j := j) (H := H) (m := k) (n := 0) g q .refl .refl w b
  exact d (r.symm.trans t)

theorem differentTimes (g : Safe z r) (d : r A B) (ij : i ≠ j)
    (p : Fixed F A) (q : Fixed G B) :
    ¬ Beta (it F m (z i 0 ·ₗ F)) (it G n (z j 0 ·ₗ G)) := by
  obtain ⟨H,h⟩ := DeedBox.Missed.iterateMap F ident m
  obtain ⟨K,k⟩ := DeedBox.Missed.iterateMap G ident n
  have u (t) := (h t).trans (itCongr .refl m (identFixed t))
  have v (t) := (k t).trans (itCongr .refl n (identFixed t))
  intro e
  exact apart g d ij ⟨0,p⟩ ⟨0,q⟩ ((u A).trans (Tail.fixedIter p _))
    ((v B).trans (Tail.fixedIter q _)) ((u _).trans (e.trans (v _).symm))

end FrontierResearch.ChoiceOrbits.Separation
