import FrontierResearch.FastestPoint.Speed

/-! A short explicit list for a missing class. This does not assert
    that it is decidable which of the listed classes is new. -/
namespace FrontierResearch.FastestPoint.Main
open T BohmView BohmSeed Bohm Directed.Budget VisibleRecursion VisibleRecursion.Time Dilation Speed
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

def Fast (F S : Closed) : Prop :=
  ∀ Z, Tail.twiceDeep F Z → Ahead S Z

theorem collision (a : Beta (Probes.sol F i) (Probes.sol F j)) (d : i ≠ j) :
    Anchor F (Probes.sol F i) 1 := by
  refine ⟨Probes.solFixed F i,?_,?_⟩
  · obtain ⟨k,w⟩ := Probes.axes a d
    refine ⟨k+1,?_⟩
    rintro (_|n) g
    · omega
    obtain ⟨t,l⟩ := w n (by omega)
    exact ⟨t,fun x => ⟨(betaFill .refl a t).trans (l x).1,(l x).2⟩⟩
  · refine ⟨1,?_⟩
    rintro H v p (_|k) t g u
    · omega
    exact extend (Generation.approximate i t (by omega) u) (by omega)

theorem repeated (a : Beta X (Probes.sol F i)) (b : Beta X (Probes.sol F j)) (d : i ≠ j) :
    Fast F X := fun _ z => Speed.trans (equivalent a)
      (fastest (collision (a.symm.trans b) d) (Nat.zero_lt_succ _) z)

theorem necessary (a : ¬ Infinite F) :
    ∃ S, Fixed F S ∧ Fast F S ∧ Axes F S ∧ ∀ h, Slow F S h := by
  obtain ⟨S,d⟩ := start a
  exact ⟨S,d.1,fun _ z => fastest d (Nat.zero_lt_succ _) z,d.2.1,
    timed a (Tail.periodDeep ⟨0,d.1⟩)⟩

theorem noFast (a : ∀ X, Fixed F X → ¬ Fast F X) : Infinite F :=
  ⟨Probes.sol F,Probes.solFixed F, fun i _j e => Classical.byContradiction
    (fun h => a _ (Probes.solFixed F i) (repeated .refl e h))⟩

theorem sparse (u : ¬ Fast F X) : ∃ j, ∀ i, Beta X (Probes.sol F i) → i = j := by
  by_cases h : ∃ i, Beta X (Probes.sol F i)
  · obtain ⟨j,a⟩ := h
    exact ⟨j,fun i b => Classical.byContradiction (fun e => u (repeated b a e))⟩
  · exact ⟨0,fun i b => (h ⟨i,b⟩).elim⟩

theorem indices (L : List Closed) (u : ∀ X ∈ L, ¬ Fast F X) :
    ∃ I : List Nat, I.length = L.length ∧ ∀ X ∈ L, ∀ i, Beta X (Probes.sol F i) → i ∈ I := by
  induction L with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons X L ih =>
    obtain ⟨j,a⟩ := sparse (u X (by simp))
    obtain ⟨I,d,w⟩ := ih (fun Y y => u Y (List.mem_cons_of_mem _ y))
    refine ⟨j::I,by simp [d],?_⟩
    intro Y y i b
    rcases List.mem_cons.mp y with rfl | y
    · exact List.mem_cons.mpr (.inl (a i b))
    · exact List.mem_cons.mpr (.inr (w Y y i b))

/-- Any L.length + 1 consecutive indices include a solution outside L
    if no listed candidate meets the additive clock test. -/
theorem outside (L : List Closed) (u : ∀ X ∈ L, ¬ Fast F X) (n : Nat) :
    ∃ i, n ≤ i ∧ i ≤ n + L.length ∧ Fixed F (Probes.sol F i) ∧
      ∀ X ∈ L, ¬ Beta X (Probes.sol F i) := by
  obtain ⟨I,d,w⟩ := indices L u
  apply Classical.byContradiction
  intro fail
  have sub : List.range' n (L.length+1) ⊆ I := by
    intro i a
    obtain ⟨k,l,rfl⟩ := List.mem_range'.mp a
    apply Classical.byContradiction
    intro miss
    exact fail ⟨_,by omega,by omega,Probes.solFixed F (n+1*k),
      fun X x b => miss (w X x _ b)⟩
  have bad := (List.nodup_range' (s := n) (n := L.length+1)).length_le_of_subset sub
  rw [List.length_range',d] at bad
  omega

theorem third (x : Fixed F X) (y : Fixed F Y) (a : ¬ Ahead X Y) (b : ¬ Ahead Y X) (n : Nat) :
    ∃ i, n ≤ i ∧ i ≤ n+2 ∧ Fixed F (Probes.sol F i) ∧
      ¬ Beta X (Probes.sol F i) ∧ ¬ Beta Y (Probes.sol F i) := by
  have q : ∀ Z ∈ [X,Y], ¬ Fast F Z := by
    intro Z z w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl | rfl
    · exact a (w _ (Tail.periodDeep ⟨0,y⟩))
    · exact b (w _ (Tail.periodDeep ⟨0,x⟩))
  obtain ⟨i,l,r,f,g⟩ := outside [X,Y] q n
  exact ⟨i,l,r,f,g X (by simp),g Y (by simp)⟩

theorem remaining (a : ∀ Z, Fixed F Z → Beta X Z ∨ Beta Y Z)
    (y : Fixed F Y) (u : ¬ Ahead X Y) :
    ∃ j, ∀ i, i ≠ j → Beta Y (Probes.sol F i) := by
  have q : ¬ Fast F X := fun d => u (d _ (Tail.periodDeep ⟨0,y⟩))
  obtain ⟨j,t⟩ := sparse q
  exact ⟨j,fun i e => (a _ (Probes.solFixed F i)).resolve_left (fun b => e (t i b))⟩

end FrontierResearch.FastestPoint.Main
