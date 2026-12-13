import FrontierResearch.FixedDescent.Bridge
import FrontierResearch.FixedDescent.Saturation

/-! Keep one actual history per tag. The same marked sites work for
    every target. Follow them even if independent copies appear later. -/
namespace FrontierResearch.FixedDescent.Live
open T Factor BohmSeed Bohm Probes Generator AllPoints Recurrence
open CanonicalSeeds (choice program)
local infixl:70 " ·ₗ " => T.app
variable {P F H X W V Y : Closed} {i j : Nat}

abbrev Paint := Nat → Closed → Nat → Closed

/-- The cutoff n supplies enough layers for a finite history. Once
    selected, the marked sites do not depend on the target Y or n. -/
def Ready (P F H : Closed) (i : Nat) (a : Paint) (W : Closed) :=
  ∃ t : T Nat, Track (compile P) i Empty.elim id W t ∧
    ∃ b, ∀ Y, Fixed F Y → ∀ n, b ≤ n →
      Chain (compile P) i id (a n Y) n ∧ Beta (sub (a n Y) t) (H ·ₗ Y)

variable {a : Paint}

theorem advance (h : Ready P F H i a W) (r : Red W V) : Ready P F H i a V := by
  obtain ⟨t,u,b,w⟩ := h
  obtain ⟨s,d,k,z⟩ := u.red r
  refine ⟨s,d,max b k,?_⟩
  intro Y f n m
  obtain ⟨g,e⟩ := w Y f n (Nat.le_trans (Nat.le_max_left ..) m)
  exact ⟨g,(z _ (g.shorter (Nat.le_trans (Nat.le_max_right ..) m))).symm.trans e⟩

/-- If all descendants disappear, the tracked template is the plain
    term even if unrelated identical seeds have been generated. -/
theorem live (h : Ready P F H i a W) (f : Fixed F Y) (ne : ¬ Beta W (H ·ₗ Y)) :
    ∃ t : T Nat, Track (compile P) i Empty.elim id W t ∧
      t ≠ closedIn W ∧ ∃ n, Beta (sub (a n Y) t) (H ·ₗ Y) := by
  obtain ⟨t,u,b,w⟩ := h
  have g := (w Y f b (Nat.le_refl _)).2
  refine ⟨t,u,?_,b,g⟩
  intro e
  rw [e,closedSub,closedSelf] at g
  exact ne g

/-- One persistent endpoint for every finite list of indices. -/
def Batch (P F H : Closed) (c : Nat → Paint) (l : List Nat) (W : Closed) :=
  ∃ D, Red W D ∧ ∀ V, Red D V → ∀ i ∈ l, Ready P F H i (c i) V

theorem collect {c : Nat → Paint} {s : Nat → Closed} (l : List Nat)
    (src : ∀ i, Ready P F H i (c i) (s i))
    (eq : ∀ i ∈ l, Beta (s i) W) : Batch P F H c l W := by
  induction l with
  | nil => exact ⟨_,.refl,fun _ _ i h => (List.not_mem_nil h).elim⟩
  | cons j l ih =>
    obtain ⟨D,d,p⟩ := ih (fun i h => eq i (List.mem_cons_of_mem _ h))
    obtain ⟨Q,r,q⟩ := churchRosser.mp ((eq j (by simp)).trans d.sound)
    refine ⟨_,d.trans q,?_⟩
    intro V v i m
    rcases List.mem_cons.mp m with rfl | h
    · exact advance (src _) (r.trans v)
    · exact p V (q.trans v) i h

def direct (_ : Nat) (Y : Closed) (_ : Nat) := const (pack Y)

theorem simple (h : Ready P F H i direct W) (f : Fixed F Y) :
    ∃ Z, Bridge.Change P i Y W Z ∧ Beta Z (H ·ₗ Y) := by
  obtain ⟨t,u,b,w⟩ := h
  refine ⟨_,Bridge.changeTrack u (direct b Y) (fun x => nomatch x) ?_,(w _ f b (Nat.le_refl b)).2⟩
  exact fun _ => (closedSelf _).symm

theorem padded (F H : Closed) (i : Nat) :
    Ready (pad F U) F H i direct (H ·ₗ sol (pad F U) i) := by
  refine ⟨closedIn H ·ₗ Tail.readSeed (pad F U) i (var 0),
    .ap (Track.plain H) (Tail.tracked _ _),0,?_⟩
  intro Y f n _
  have h : Fixed (pad F U) Y := (Beta.app (constApply F U) .refl).trans f
  refine ⟨fun _ _ => fixedLayer (packFixed h) _,?_⟩
  rw [sub,closedSub,closedSelf,Tail.readSeedSub,sub]
  exact .app .refl ((Tail.truncClosed (pad F U) i 0 Y).trans h)

/-- A direct redirection for the marker's own solution is a β identity.
    Thus accidental copies cannot fake this test for an unrelated class. -/
theorem recover {Z : Closed} (h : Bridge.Change P i (sol P i) W Z) : Beta W Z := by
  obtain ⟨v,p,q⟩ := Bridge.abstractSites h (f := Empty.elim) (x := true)
    (s := fill ident (sol P i)) (t := fill ident (sol P i))
    (fun x => nomatch x) (fun x => nomatch x) (closedSelf _).symm (closedSelf _).symm
  exact p.symm.trans q

theorem exactClass :
    (∃ V, Red W V ∧ Ready (pad F U) F H i direct V) ↔
      Beta (H ·ₗ sol (pad F U) i) W := by
  constructor
  · rintro ⟨V,r,d⟩
    obtain ⟨Z,h,b⟩ := simple d (unpadFixed (solFixed _ _))
    exact (r.sound.trans ((recover h).trans b)).symm
  · intro e
    obtain ⟨V,l,r⟩ := churchRosser.mp e
    exact ⟨V,r,advance (padded F H i) l⟩

theorem generates (F : Closed) (i : Nat) :
    Universal (seed (compile (pad F U)) i : Closed) :=
  fun D => throughTerm (seedGenerates _ _ _) (universalU D)

/-- A repeated class or an explicit sequence of different classes. -/
theorem repeated {s : Nat → Closed} (hs : ∀ i, Fixed F (s i)) (fin : ¬ Infinite F) :
    ∃ i, ∀ b, ∃ j, b ≤ j ∧ Beta (s i) (s j) := by
  apply Classical.byContradiction
  intro h
  have limit (i : Nat) : ∃ b, ∀ j, b ≤ j → ¬ Beta (s i) (s j) := by
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨i,fun b => Classical.byContradiction fun p => no ⟨b,?_⟩⟩
    exact fun j l e => p ⟨j,l,e⟩
  let next (i : Nat) := max (i+1) (Classical.choose (limit i))
  let g : Nat → Nat := Nat.rec 0 (fun _ x => next x)
  have step (k : Nat) : g k + 1 ≤ g (k+1) := Nat.le_max_left _ _
  have inc {k j : Nat} (l : k ≤ j) : g k ≤ g j := by
    induction l with
    | refl => exact Nat.le_refl _
    | step l ih => exact Nat.le_trans ih (Nat.le_of_succ_le (step _))
  have sep (i j : Nat) (l : i < j) : ¬ Beta (s (g i)) (s (g j)) :=
    Classical.choose_spec (limit (g i)) (g j) (Nat.le_trans (Nat.le_max_right _ _) (inc l))
  apply fin
  refine ⟨fun i => s (g i),fun i => hs _,?_⟩
  intro i j e
  have u : ¬ i < j := fun a => sep _ _ a e
  have v : ¬ j < i := fun a => sep _ _ a e.symm
  omega

/-- One fixed class works for every observation. Each chosen group
    independently recovers every observed fixed point. -/
theorem necessary (fin : ¬ Infinite F) :
    ∃ X, Fixed F X ∧ ∃ good : Nat → Prop, (∀ b, ∃ j, b ≤ j ∧ good j) ∧
      ∀ H W, Beta (H ·ₗ X) W → ∀ l : List Nat, (∀ i ∈ l, good i) →
        Batch (pad F U) F H (fun _ => direct) l W := by
  let s := fun i => sol (pad F U) i
  have f : ∀ i, Fixed F (s i) := fun _ => unpadFixed (solFixed _ _)
  obtain ⟨i,h⟩ := repeated f fin
  refine ⟨s i,f i,fun j => Beta (s i) (s j),h,?_⟩
  intro H W w l k
  exact collect (s := fun j => H ·ₗ s j) l (padded F H)
    (fun j p => (Beta.app .refl (k j p).symm).trans w)

/-- C022 has the same obstruction if one permits substitution by
    depth, even to reach a point outside every canonical class. -/
def finitePaint (i n : Nat) (Y : Closed) (d : Nat) :=
  nest (compile program) i (pack (const Y)) (n-d)

theorem byDepthChoice (F H : Closed) (i : Nat) :
    Ready program F H i (finitePaint i) (H ·ₗ (choice i ·ₗ F)) := by
  refine ⟨closedIn H ·ₗ (Tail.readSeed program i (var 0) ·ₗ closedIn F),
    .ap (Track.plain H) (.ap (Tail.tracked _ _) (Track.plain F)),0,?_⟩
  intro Y f n _
  refine ⟨nestChain _ _ _ (Nat.le_refl _),?_⟩
  rw [sub,sub,closedSub,closedSub,closedSelf,closedSelf,Tail.readSeedSub,sub,finitePaint,Nat.sub_zero]
  apply Beta.app .refl
  exact (Beta.app (Tail.truncClosed program i n (const Y)) .refl).trans
    ((CanonicalSeeds.iterate F Y (n+1)).trans (Tail.fixedIter f _))

theorem collapsed (m : Choices.Menu) (H : Closed)
    (w : Beta (H ·ₗ Stages.entry (Canonical.data m) 0) W) (l : List Nat) :
    Batch program (Canonical.outer (Canonical.data m)) H finitePaint l W := by
  let F := Canonical.outer (Canonical.data m)
  exact collect (s := fun j => H ·ₗ (choice j ·ₗ F)) l (byDepthChoice F H)
    (fun i _ => (Beta.app .refl (Canonical.same m (CanonicalSeeds.isFpc i))).trans w)

end FrontierResearch.FixedDescent.Live
