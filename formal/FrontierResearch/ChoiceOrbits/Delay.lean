import FrontierResearch.ChoiceOrbits.Scan

/-! Protect one new row simultaneously for every listed request and
    carry the remaining equation into the next test. -/
namespace FrontierResearch.ChoiceOrbits.Delay
open T Histories Equations RawChange.Ground Scan
open Injective (it itCongr box fst snd fstBox sndBox subBox boxCongr Periodic periodicCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G A B X Y a b x y u v : Closed} {P : TailAssignments.Test} {s : Nat → Closed}

open TailAssignments (Test Hit Fails move either)

variable {L : Requests}

theorem absorb (ok : Deep L G) {z : Closed} {i : Data.D} {n : Nat}
    (d : Beta u (it G n z)) (h : L.check i = Data.D.z)
    (e : Extend (L.op i ·ₗ u) (L.target i) a b) : ∃ v, Extend z v a b := by
  obtain ⟨r,k⟩ := ok i h n
  have p : Extend (it G n z) (it G n r) a b := by
    refine least (generated _) ?_ e
    rintro _ _ ⟨rfl,rfl⟩
    exact along (generated _) (context (generated _) (L.op i) (.add ⟨rfl,rfl⟩))
      (.app .refl d.symm) k
  exact ⟨r,PeriodicRows.delayed .refl .refl p⟩

theorem history (ok : Deep L G) (P : Test) :
    ∃ s, Back G s ∧ ¬ Later L P (s 0) ident ident := by
  obtain ⟨z,v⟩ := protect P.scan P.valid
  have safe : Safe G z (fun u => Later L P u ident ident) := by
    rintro n u d ⟨i,h,a,b,e,m⟩
    have k : Extend (L.op i ·ₗ u) (L.target i) a b := by
      refine least (generated _) ?_ e
      rintro _ _ ⟨rfl,rfl⟩
      exact boxEq (generated _) (.add ⟨rfl,rfl⟩) (.base .refl)
    obtain ⟨r,w⟩ := absorb ok d h k
    obtain ⟨_,_,l,q,k⟩ := v r _ _ w
    exact k (P.stable l.symm q.symm m)
  obtain ⟨s,h,t,_⟩ := avoid listing (allCases L P).1 emptySearch safe
    (B := z) (fun _ _ _ b => b)
  exact ⟨s,h,t⟩

theorem advance (ok : Deep L G) (P : Test) :
    ∃ s Q, Back G s ∧ ∀ x y, Hit Q x y ↔ Later L P (s 0) x y := by
  obtain ⟨s,b,no⟩ := history ok P
  obtain ⟨B,test,k⟩ := (allCases L P).2 (s 0)
  have stable : Stable B := by
    intro x y a b l r w
    obtain ⟨i,p,c,d,e,m⟩ := (k _ _).mp w
    exact (k _ _).mpr ⟨i,p,c,d,move (boxCongr .refl l) (boxCongr .refl r) e,m⟩
  have valid (x y : Closed) (h : Beta x y) : ¬ B (x ·ₗ y) := by
    intro w
    obtain ⟨i,p,c,d,e,m⟩ := (k _ _).mp w
    refine no ⟨i,p,c,d,least (generated _) ?_ e,m⟩
    rintro _ _ ⟨rfl,rfl⟩
    have q : Extend (box (L.op i ·ₗ s 0) ident) (box (L.target i) ident) (L.op i ·ₗ s 0) (L.target i) :=
      along (generated _) (.apply (.add ⟨rfl,rfl⟩) (.base .refl)) (fstBox _ _) (fstBox _ _)
    exact boxEq (generated _) q (.base h)
  exact ⟨s,⟨B,test,stable,valid⟩,b,k⟩

/-- The accumulating test from TailAssignments, now allowing the
    request in the next row to be chosen inside Later. -/
theorem schedule (ok : Deep L G) (R : Nat → Rel) (d : ∀ i, Detects (R i)) :
    ∃ (s : TailAssignments.Table) (P : Nat → Test), (∀ i, Back G (s i)) ∧
      (∀ i a b, R i a b → Hit (P i) a b) ∧
      ∀ i x y, Later L (P i) (s i 0) x y → Hit (P (i+1)) x y := by
  have ex (i) : ∃ Q : Test, ∀ a b, R i a b → Hit Q a b := by
    obtain ⟨Q,l,r,m,h⟩ := d i
    exact ⟨⟨Q,l,r,m⟩,h⟩
  let tag := fun i => Classical.choose (ex i)
  have step (Q : Test) : ∃ v : (Nat → Closed) × Test,
      Back G v.1 ∧ ∀ x y, Hit v.2 x y ↔ Later L Q (v.1 0) x y := by
    obtain ⟨s,T,h,k⟩ := advance ok Q
    exact ⟨(s,T),h,k⟩
  let go := fun Q => Classical.choose (step Q)
  let tests : Nat → Test := Nat.rec (tag 0) (fun i Q => either (tag (i+1)) (go Q).2)
  refine ⟨fun i => (go (tests i)).1,tests,fun i => (Classical.choose_spec (step (tests i))).1,?_,?_⟩
  · intro i a b h
    have e := Classical.choose_spec (ex i) a b h
    cases i with
    | zero => exact e
    | succ i => exact Or.inl e
  · intro i x y h
    exact Or.inr (((Classical.choose_spec (step (tests i))).2 x y).mpr h)

end FrontierResearch.ChoiceOrbits.Delay
