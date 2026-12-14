import FrontierResearch.PeriodicOpen.Block

/-! Keep every period and every eventual return, with arbitrary finite
    delays over one fixed class. -/
namespace FrontierResearch.PeriodicOpen.Lift
open T Stages Block
open Injective (box boxCongr project fst snd fstBox sndBox it itAdd itCongr Periodic
  lift mapped unfoldLift backPeriod periodicCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {G X Y A B : Closed} {c : Stages.Data} {i j n r : Nat}

abbrev op (c : Stages.Data) (G : Closed) := lift (classifier c) G
def key (c : Stages.Data) := classifier c ·ₗ box ident ident

theorem read (b : Book c) (H X : Closed) :
    Beta (classifier c ·ₗ box H X) (key c) ↔ Hit H X := by
  have h := (Block.pair ident ident).mpr (periodic (Injective.idPeriod _))
  rw [key,b]
  constructor
  · rintro (d|u)
    · exact (Block.pair _ _).mp (stable d.symm h)
    · exact (Block.pair _ _).mp u.1
  · exact fun e => .inr ⟨(Block.pair _ _).mpr e,h⟩

theorem cancelBefore (b : Book c) (e : Beta (op c G ·ₗ X) (op c G ·ₗ Y))
    (w : ¬ Hit (op c G) X) : Beta X Y := by
  have h := (project ((unfoldLift _ _ _).symm.trans (e.trans (unfoldLift _ _ _)))).2
  rcases (b _ _).mp h with u|v
  · exact (project u).2
  exact False.elim (w ((Block.pair _ _).mp v.1))

theorem printed (b : Book c) (w : Hit (op c G) (it (op c G) i X)) :
    Beta (it (op c G) (i+1) X) (box (it G (i+1) (fst X)) (key c)) :=
  (unfoldLift _ _ _).trans (boxCongr (.app .refl (mapped _ _ _ _)) ((read b _ _).mpr w))

theorem canonical (b : Book c) (p : Periodic (op c G) X) :
    Beta X (box (fst X) (key c)) := by
  obtain ⟨i,d⟩ := p
  exact d.symm.trans ((printed b (forward (periodic ⟨i,d⟩) i)).trans
    (boxCongr (Injective.forth d) .refl))

theorem liftBack (b : Book c) (d : Beta (it G (i+1) A) A) :
    Beta (it (op c G) (i+1) (box A (key c))) (box A (key c)) := by
  have e := backPeriod (classifier c) d
  have u := (canonical b ⟨i,e⟩).trans (boxCongr (fstBox _ _) .refl)
  exact (itCongr .refl (i+1) u).symm.trans (e.trans u)

theorem returns (b : Book c) :
    Beta (it (op c G) (i+1) X) X ↔
    Beta X (box (fst X) (key c)) ∧ Beta (it G (i+1) (fst X)) (fst X) := by
  constructor
  · exact fun h => ⟨canonical b ⟨i,h⟩,Injective.forth h⟩
  · rintro ⟨e,h⟩
    exact (itCongr .refl _ e).trans ((liftBack b h).trans e.symm)

theorem after (b : Book c) :
    Beta (it (op c G) (i+1) (it (op c G) (n+1) X)) (it (op c G) (n+1) X) ↔
    Hit (op c G) (it (op c G) n X) ∧
    Beta (it G (i+1) (it G (n+1) (fst X))) (it G (n+1) (fst X)) := by
  constructor
  · intro h
    obtain ⟨e,u⟩ := (returns b).mp h
    have y := (project ((unfoldLift _ _ _).symm.trans e)).2
    have q := mapped (classifier c) G X (n+1)
    exact ⟨(read b _ _).mp y,(itCongr .refl _ q).symm.trans (u.trans q)⟩
  · rintro ⟨w,u⟩
    have y := printed b w
    exact (itCongr .refl _ y).trans ((liftBack b u).trans y.symm)

/-- Off the image, the first entry is determined by actual names of
    forward iterates. No membership decision is required. -/
def Outside (H X : Closed) := ∀ y, ¬ Beta X (H ·ₗ y)

theorem rewind (b : Book c) (z : Outside (op c G) X)
    (d : ∀ j, j < n → ¬ Hit (op c G) (it (op c G) j X))
    (e : Beta (it (op c G) n X) (it (op c G) i Y)) :
    ∃ r, i+r = n ∧ Beta (it (op c G) r X) Y := by
  induction i generalizing n with
  | zero => exact ⟨n,Nat.zero_add n,e⟩
  | succ i ih =>
    cases n with
    | zero => exact False.elim (z _ e)
    | succ n =>
      obtain ⟨r,a,h⟩ := ih (n := n) (fun j t => d j (by omega))
        (cancelBefore b e (d n (by omega)))
      exact ⟨r,by omega,h⟩

theorem entryTime (b : Book c) (z : Outside (op c G) X) :
    Hit (op c G) (it (op c G) n X) ↔
    ∃ i r, i+r ≤ n ∧ Beta (it (op c G) r X) (source i) := by
  constructor
  · intro h
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases k : ∃ j, j < n ∧ Hit (op c G) (it (op c G) j X)
      · obtain ⟨j,a,t⟩ := k
        obtain ⟨i,r,u,e⟩ := ih j a t
        exact ⟨i,r,by omega,e⟩
      obtain ⟨i,m,e⟩ := h
      obtain ⟨r,a,t⟩ := rewind b z (fun j u v => k ⟨j,u,v⟩) e
      exact ⟨i,r,by omega,t⟩
  · rintro ⟨i,r,d,e⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
    refine ⟨i,k,?_⟩
    rw [Nat.add_comm i r,Nat.add_assoc,itAdd]
    exact itCongr .refl _ e

def start (A : Closed) (j : Nat) := box A (box (witness j) ident)

theorem outside (c : Stages.Data) (G A : Closed) (j : Nat) :
    Outside (op c G) (start A j) := by
  intro y e
  exact Payload.notPair c _ _ _ (project (e.trans (unfoldLift _ _ _))).2.symm

def Early (c : Stages.Data) (G A : Closed) (i j : Nat) :=
  ∃ r, Beta (it (op c G) r (start A j)) (source i) ∧
    ∀ u, u < r → ¬ Hit (op c G) (it (op c G) u (start A j))

theorem oneStart (b : Book c) (u : Early c G A n i) (v : Early c G A n j) : i = j := by
  obtain ⟨_,e,d⟩ := u
  obtain ⟨_,f,_⟩ := v
  obtain ⟨r,_,h⟩ := rewind b (outside c G A i) d (e.trans f.symm)
  cases r with
  | zero => exact witnessDistinct _ _ (project (project h).2).1
  | succ r => exact False.elim (outside c G A j _ h.symm)

theorem noEarly (b : Book c) (G A : Closed) (n : Nat) :
    ∃ m, ∀ j, m ≤ j → ∀ i, i ≤ n → ¬ Early c G A i j := by
  have one (i : Nat) : ∃ m, ∀ j, m ≤ j → ¬ Early c G A i j := by
    by_cases h : ∃ k, Early c G A i k
    · obtain ⟨k,h⟩ := h
      exact ⟨k+1,fun j e t => Nat.ne_of_lt e (oneStart b h t)⟩
    exact ⟨0,fun j _ t => h ⟨j,t⟩⟩
  induction n with
  | zero =>
    obtain ⟨m,e⟩ := one 0
    exact ⟨m,fun j t i d => by rw [show i = 0 by omega]; exact e j t⟩
  | succ n ih =>
    obtain ⟨m,e⟩ := one (n+1)
    obtain ⟨k,d⟩ := ih
    refine ⟨max m k,fun j t i a => ?_⟩
    by_cases g : i = n+1
    · rw [g]; exact e j (by omega)
    exact d j (by omega) i (by omega)

theorem late (b : Book c) (G A : Closed) (n : Nat) :
    ∃ m, ∀ j, m ≤ j → ¬ Hit (op c G) (it (op c G) n (start A j)) := by
  obtain ⟨m,h⟩ := noEarly b G A n
  refine ⟨m,fun j d => ?_⟩
  suffices a : ∀ u, u ≤ n → ¬ Hit (op c G) (it (op c G) u (start A j)) from a n (Nat.le_refl _)
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro l t
    obtain ⟨i,r,v,e⟩ := (entryTime b (outside _ _ _ _)).mp t
    exact h j d i (by omega) ⟨r,e,fun q g => ih q (by omega) (by omega)⟩

theorem noReturn (b : Book c) (G A : Closed) (n : Nat) :
    ∃ m, ∀ j, m ≤ j → ¬ Periodic (op c G) (it (op c G) n (start A j)) := by
  obtain ⟨m,e⟩ := late b G A n
  exact ⟨m,fun j a p => e j a (periodic p)⟩

theorem noLaw (b : Book c) (G : Closed) (n i : Nat) :
    ¬ ∀ X : Closed, Beta (it (op c G) (n+(i+1)) X) (it (op c G) n X) := by
  intro h
  obtain ⟨m,e⟩ := noReturn b G ident n
  exact e m (Nat.le_refl _) ⟨i,by rw [← itAdd]; exact h _⟩

theorem settles (b : Book c) (a : Fixed G A) (j : Nat) :
    ∃ n, Beta (it (op c G) n (start A j)) (box A (key c)) := by
  obtain ⟨i,w⟩ := enters (op c G) (start A j)
  exact ⟨i+1,(printed b w).trans (boxCongr
    ((itCongr .refl (i+1) (fstBox _ _)).trans (Tail.fixedIter a (i+1))) .refl)⟩

/-- The two starts and their entry times may be unrelated. -/
theorem eventual (b : Book c) (G X Y : Closed) :
    ∃ n, ∀ i j, Beta (it (op c G) (n+i) X) (it (op c G) (n+j) Y) ↔
      Beta (it G (n+i) (fst X)) (it G (n+j) (fst Y)) := by
  obtain ⟨k,u⟩ := enters (op c G) X
  obtain ⟨l,v⟩ := enters (op c G) Y
  refine ⟨k+l+1,fun i j => ?_⟩
  rw [Nat.add_right_comm (k+l) 1 i,Nat.add_right_comm (k+l) 1 j]
  have a : Hit (op c G) (it (op c G) (k+l+i) X) := by
    rw [Nat.add_assoc,itAdd]; exact forward u _
  have d : Hit (op c G) (it (op c G) (k+l+j) Y) := by
    rw [Nat.add_comm k l,Nat.add_assoc,itAdd]; exact forward v _
  exact ⟨fun h => (project ((printed b a).symm.trans (h.trans (printed b d)))).1,
    fun h => (printed b a).trans ((boxCongr h .refl).trans (printed b d).symm)⟩

theorem fixed (b : Book c) :
    Fixed (op c G) X ↔ ∃ A, Fixed G A ∧ Beta X (box A (key c)) := by
  constructor
  · intro h
    obtain ⟨e,d⟩ := (returns b (i := 0)).mp h
    exact ⟨_,d,e⟩
  · rintro ⟨A,a,e⟩
    exact (Beta.app .refl e).trans ((liftBack b (i := 0) a).trans e.symm)

theorem uniform : ∃ U K : Closed, ∀ G : Closed,
    (∀ X : Closed, Fixed (U ·ₗ G) X ↔ ∃ A, Fixed G A ∧ Beta X (box A K)) ∧
    (∀ X : Closed, ∀ i, Beta (it (U ·ₗ G) (i+1) X) X ↔
      Beta X (box (fst X) K) ∧ Beta (it G (i+1) (fst X)) (fst X)) ∧
    (∀ X Y : Closed, ∃ n, ∀ i j, Beta (it (U ·ₗ G) (n+i) X) (it (U ·ₗ G) (n+j) Y) ↔
      Beta (it G (n+i) (fst X)) (it G (n+j) (fst Y))) ∧
    (∀ n i, ¬ ∀ X : Closed, Beta (it (U ·ₗ G) (n+(i+1)) X) (it (U ·ₗ G) n X)) := by
  obtain ⟨c,b⟩ := existsBook
  refine ⟨Injective.uniform (classifier c),key c,fun G => ?_⟩
  have u := Injective.uniformApply (classifier c) G
  refine ⟨fun X => ?_,fun X i => ?_,fun X Y => ?_,fun n i h => ?_⟩
  · exact (JointImages.Test.iffOf (.app u .refl) .refl).trans (fixed b)
  · exact (JointImages.Test.iffOf (itCongr u _ .refl) .refl).trans (returns b)
  · obtain ⟨k,t⟩ := eventual b G X Y
    exact ⟨k,fun i j => (JointImages.Test.iffOf (itCongr u _ .refl)
      (itCongr u _ .refl)).trans (t i j)⟩
  exact noLaw b G n i (fun X => (itCongr u _ .refl).symm.trans
    ((h X).trans (itCongr u _ .refl)))

end FrontierResearch.PeriodicOpen.Lift
