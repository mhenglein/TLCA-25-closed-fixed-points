import FrontierResearch.DuplicationGroups.Context

/-! At a fixed argument, the *same* replacement works in every generation,
    even when a single label is copied and the copies unfold separately. -/
namespace FrontierResearch.DuplicationGroups.Uniform
open T Factor BohmSeed Bohm Generator AllPoints Recurrence Probes Width Calls Context
open FixedDescent.CanonicalSeeds (step program choice isFpc)
local infixl:70 " ·ₗ " => T.app
variable {F W V X H : Closed} {j : Nat → Nat} {a : T Nat}

def marks (j : Nat → Nat) (k : Nat) := some (j k)
def fuels (j : Nat → Nat) (k : Nat) : Closed := token step (j k)
def compatible (F : Closed) (j : Nat → Nat) (u : Nat → Closed) :=
  ∀ k, Fixed F (call F (j k) (u k))

theorem unroll (F : Closed) (i : Nat) (z : Closed) (h : Fixed F (call F i z)) :
    Beta (call F i z) (call F i (layer (compile program) i z)) := by
  have w := unfoldCall F i z
  rw [closedSelf] at w
  exact h.symm.trans w.symm

theorem expandSafe {t : T (Nat × Bool)}
    (h : Safe F (marks j) (ren Prod.fst t)) :
    Safe F (marks j) (sub (Copies.expand (compile program) j) t) ∧
    ∀ u, compatible F j u →
      Beta (sub u (ren Prod.fst t)) (sub u (sub (Copies.expand (compile program) j) t)) := by
  obtain ⟨d,z,w⟩ := pull (g := fun k => marks j k.1) h (fun _ => rfl)
  constructor
  · apply back (applySub z _)
    apply fillFull w
    · intro _ k; cases k
    rintro ⟨x,_|_⟩ i l
    · cases Option.some.inj l
      exact ofFull (.marked rfl .refl)
    · cases Option.some.inj l
      exact back (unfoldCall F (j x) (var x))
        (ofFull (.app (fullClosed _ _ _) (.marked rfl .refl)))
  intro u l
  rw [subRen,subSub]
  refine (applySub z _).trans (Beta.trans ?_ (applySub z _).symm)
  apply agree w
  · intro _ k; cases k
  rintro ⟨x,_|_⟩ i k
  · cases Option.some.inj k; exact .refl
  · cases Option.some.inj k
    simp only [Copies.expand,if_true,layerSub,sub]
    exact unroll F (j x) (u x) (l x)

theorem follow (h : Safe F (marks j) a) (p : Red (sub (fuels j) a) V) :
    ∃ b, sub (fuels j) b = V ∧ ∀ u, compatible F j u → Beta (sub u a) (sub u b) := by
  have s : Copies.Inst (compile program) (marks j) (fuels j) := fun _ => .inr ⟨_,rfl,rfl⟩
  generalize eq : sub (fuels j) a = y at p
  induction p generalizing a with
  | refl => exact ⟨_,eq,fun _ _ => .refl⟩
  | step p _ ih =>
    rw [← eq] at p
    obtain ⟨w,t,y,rfl,k⟩ := Copies.separate s p
    obtain ⟨safe,change⟩ := expandSafe h
    obtain ⟨b,r,d⟩ := ih (back k.sound.symm safe) y
    exact ⟨b,r,fun u l => (change u l).trans ((applySub k.sound u).trans (d u l))⟩

def start (F : Closed) (j : Nat → Nat) (t : T Nat) :=
  sub (fun k => call F (j k) (var k)) t

theorem startSub (F : Closed) (j : Nat → Nat) (u : Nat → Closed) (t : T Nat) :
    sub u (start F j t) = sub (fun k => call F (j k) (u k)) t := by
  simp only [start,subSub,callSub,sub]

theorem original (F : Closed) (j : Nat → Nat) (t : T Nat) :
    sub (fuels j) (start F j t) = sub (fun k => choice (j k) ·ₗ F) t := by
  simp only [startSub,call,Tail.readSeed,closedSelf]; rfl

/-- This quantified conclusion also covers mixtures of unchanged calls
    and replacements. It gives their exact context, with no diagonal law. -/
theorem atEveryReduct (F : Closed) (j : Nat → Nat) (t : T Nat)
    (p : Red (sub (fun k => choice (j k) ·ₗ F) t) V) :
    ∃ b, sub (fuels j) b = V ∧
      ∀ u, compatible F j u → Beta (sub u b) (sub (fun k => call F (j k) (u k)) t) := by
  have s : Safe F (marks j) (start F j t) := by
    apply fillFull (noMarks _ _)
    · intro k _
      exact ofFull (.marked rfl .refl)
    · intro _ _ d; cases d
  rw [← original F j t] at p
  obtain ⟨b,e,q⟩ := follow s p
  exact ⟨b,e,fun u k => (q u k).symm.trans (by rw [startSub]; exact .refl)⟩

def paintAt (j : Nat → Nat) (k : Nat) (Y : Closed) (l : Nat) :=
  if l = k then paint (const Y) else fuels j l

theorem unchanged (F : Closed) (j : Nat → Nat) (k : Nat) :
    call F (j k) (fuels j k) = choice (j k) ·ₗ F := by
  simp only [call,Tail.readSeed,closedSelf]; rfl

theorem changed (F : Closed) (i : Nat) {Y : Closed} (h : Fixed F Y) :
    Beta (call F i (paint (const Y))) Y := by
  rw [call,closedSelf]
  exact Canonical.callPaint _ _ _ h

theorem allowed (j : Nat → Nat) (k : Nat) {Y : Closed} (h : Fixed F Y) :
    compatible F j (paintAt j k Y) := by
  intro l
  unfold paintAt
  split
  · have a := changed _ (j l) h
    exact (Beta.app .refl a).trans (h.trans a.symm)
  · rw [unchanged]
    exact (FrontierResearch.Canonical.called (isFpc _) .refl).fixed

def groups (F H : Closed) (j : Nat → Nat) (n : Nat) (V : Closed) :=
  ∃ t, sub (fuels j) t = V ∧ ∀ a, a ≤ n → ∀ Y, Fixed F Y →
    Beta (sub (paintAt j a Y) t) (H ·ₗ Y)

theorem batch {b : T Bool} (x : Fixed F X) (h : Axes F X b)
    (same : ∀ i, Beta (choice i ·ₗ F) X) (w : Beta W (H ·ₗ X))
    (j : Nat → Nat) (n : Nat) :
    ∃ D, Red W D ∧ ∀ V, Red D V → groups F H j n V := by
  let t := closedIn H ·ₗ tree b n
  have q : Beta (sub (fun k => choice (j k) ·ₗ F) t) W := by
    simp only [t,sub,closedSub,closedSelf]
    exact (Beta.app .refl (rest x h (fun _ _ => same _))).trans w.symm
  obtain ⟨D,l,r⟩ := churchRosser.mp q
  refine ⟨_,r,?_⟩
  intro Z v
  obtain ⟨a,p,s⟩ := atEveryReduct F j t (l.trans v)
  refine ⟨a,p,?_⟩
  intro k d Y y
  apply (s _ (allowed j k y)).trans
  simp only [t,sub,closedSub,closedSelf]
  apply Beta.app .refl
  apply select x h d y
  · rw [paintAt,if_pos rfl]
    exact changed _ _ y
  intro m _ ne
  rw [paintAt,if_neg ne,unchanged]
  exact same _

theorem c022 (m : Choices.Menu) (w : Beta W (H ·ₗ Stages.entry (FrontierResearch.Canonical.data m) 0))
    (j : Nat → Nat) (n : Nat) :
    ∃ D, Red W D ∧ ∀ V, Red D V →
      groups (FrontierResearch.Canonical.outer (FrontierResearch.Canonical.data m)) H j n V :=
  batch (FrontierResearch.Canonical.leftChoice m 0).fixed (Canonical.axesAt m)
    (fun i => FrontierResearch.Canonical.same m (isFpc i)) w j n

/-- Keep the source seeds. First project each target to a fixed point
    of C. The target is chosen only after the common endpoint and labels. -/
theorem lifted {P Q G : Closed} (m : Choices.Menu)
    (iso : Transfer.Maps (FrontierResearch.Canonical.outer (FrontierResearch.Canonical.data m)) G
      (fun Z => P ·ₗ Z) (fun Z => Q ·ₗ Z))
    (w : Beta W (H ·ₗ (Q ·ₗ Stages.entry (FrontierResearch.Canonical.data m) 0)))
    (j : Nat → Nat) (n : Nat) :
    ∃ D, Red W D ∧ ∀ V, Red D V → ∃ t, sub (fuels j) t = V ∧
      ∀ a, a ≤ n → ∀ Y, Fixed G Y → Beta (sub (paintAt j a (P ·ₗ Y)) t) (H ·ₗ Y) := by
  let h := lam (ren some H ·ₗ (ren some Q ·ₗ var none))
  have eval (Z : Closed) : Beta (h ·ₗ Z) (H ·ₗ (Q ·ₗ Z)) := by
    apply Beta.trans .root
    rw [sub,sub,cancel,cancel]
    exact .refl
  obtain ⟨D,d,l⟩ := c022 m (w.trans (eval _).symm) j n
  refine ⟨D,d,?_⟩
  intro U r
  obtain ⟨t,s,k⟩ := l U r
  exact ⟨t,s,fun a b Y y => (k a b _ (iso.down Y y)).trans
    ((eval _).trans (.app .refl (iso.right Y y)))⟩

end FrontierResearch.DuplicationGroups.Uniform
