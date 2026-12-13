import FrontierResearch.DuplicationGroups.CompareRows

/-! Choose the delay after fixing the competing output. Forcing its
    comparison with C costs a finite number of left rounds. A generic
    call met along the way is exposed at no cost to the left path. -/
namespace FrontierResearch.DuplicationGroups.Slow
open T Stages Together Directed Directed.Budget
open FrontierResearch.Canonical (box outer inner dual dualOut data Generic expose)
local infixl:70 " ·ₗ " => T.app
variable {c : Stages.Data} {m : Choices.Menu} {i b : Nat} {X Y R S K : Closed}

def state (c : Stages.Data) (b : Nat) := Delay.point (b+1) (Shorten.fn (dual c))
def point (c : Stages.Data) (b : Nat) := box (state c b)

theorem fixed (c : Stages.Data) (b : Nat) : Fixed (outer c) (point c b) := by
  have red : Red (state c b) (inner c (point c b)) := by
    rw [point,←dualOut]
    exact (Delay.unfoldPoint _ _).trans Generator.fire
  exact (expose _ _).par.sound.trans (.lam (.app .refl (Factor.weaken red.sound.symm some)))

theorem anchor (m : Choices.Menu) (g : Generic (outer (data m)) R) :
    Beta R (entry (data m) 0) := by
  obtain ⟨p,l,h⟩ := g
  have d : Beta (Choices.call (lam p)) p := (Generator.openRed (Red.refl (m := lam p))).sound
  have f : Choices.Fpc (lam p) := d.trans (l.trans (.app .refl d.symm))
  exact h.red.sound.trans (Beta.root.symm.trans (FrontierResearch.Canonical.same m f))

def Other (c : Stages.Data) (S R : Closed) := R = S ∨ Generic (outer c) R

theorem keep (m : Choices.Menu) (g : Other (data m) S R)
    {Z} (h : Project.Source (data m) R Z) : Other (data m) S Z := by
  rcases h with rfl | ⟨k,rfl | rfl⟩
  · exact g
  · exact .inr (FrontierResearch.Canonical.leftChoice m k)
  · exact .inr (FrontierResearch.Canonical.rightChoice m k)

theorem blocked (y : Fixed (outer (data m)) Y) (off : ¬ Beta Y (entry (data m) 0))
    (diff : ¬ Beta Y S) (g : Other (data m) S R) :
    CompareRows.Blocked True (data m) Y R := by
  intro _ j N s z src st a e
  obtain ⟨M,o,d⟩ := CompareRows.contact m y src st a e
  rcases keep m g o with rfl | h
  · exact diff d
  · exact off (d.trans (anchor m h))

theorem prepare (cost : Compare b S (box (inner c S))) (g : Other c S R)
    (p : Meet True c X Y i (point c b) R) :
    ∃ N, Other c S N ∧ Meet True c X Y (i+b) (state c b) (inner c N) := by
  rcases g with rfl | h
  · exact ⟨_,.inl rfl,CompareRows.boxes (onRight p cost)⟩
  obtain ⟨N,k,w⟩ := FrontierResearch.Canonical.next h
  obtain ⟨_,_,l,r,d⟩ := p
  obtain ⟨_,rfl,_⟩ := binder l
  obtain ⟨_,rfl,t⟩ := Together.abs d
  have a := FrontierResearch.Canonical.through (w.trans (.step (expose _ _) .refl)) r
  exact ⟨N,.inr k,CompareRows.boxes ⟨_,_,pad l (by omega),a,.lam t⟩⟩

theorem pay (p : Meet True c X Y (i+b) (state c b) (inner c R)) :
    ∃ j, j < i ∧ Meet True c X Y j (inner c (point c b)) (inner c R) := by
  obtain ⟨_,_,l,r,d⟩ := p
  have w := r
  rw [inner,outBody] at w
  obtain ⟨_,rfl,_⟩ := Shorten.binder w
  obtain ⟨_,rfl,t⟩ := Together.abs (flip d)
  obtain ⟨j,e,u⟩ := Delay.spent (h := b+1) l
  have a : Red (Delay.half (b+1) ·ₗ Delay.seed (b+1) ·ₗ Delay.code (Shorten.fn (dual c)))
      (inner c (point c b)) := by
    rw [point,←dualOut]
    exact (Delay.restart _ _).trans Generator.fire
  exact ⟨j,by omega,onLeft ⟨_,_,u,r,flip (.lam t)⟩ a⟩

theorem descend (cost : Compare b S (box (inner (data m) S)))
    (y : Fixed (outer (data m)) Y) (off : ¬ Beta Y (entry (data m) 0))
    (diff : ¬ Beta Y S) {i : Nat} {R : Closed} (g : Other (data m) S R)
    (p : Meet True (data m) X Y i (point (data m) b) R) : False := by
  obtain ⟨_,w,z⟩ := prepare cost g p
  obtain ⟨j,lt,t⟩ := pay z
  obtain ⟨N,s,e⟩ := CompareRows.project (blocked y off diff w) t
  exact descend cost y off diff (keep m w s) e
termination_by i

/-- One distinguished hit suffices for each comparison budget.
    The map need not respect fixedness anywhere else. -/
theorem forced (m : Choices.Menu) (x : Fixed (outer (data m)) X) (y : Fixed (outer (data m)) Y)
    (off : ¬ Beta Y (entry (data m) 0)) (cost : Compare b S (box (inner (data m) S)))
    (l : Beta (K ·ₗ X) (point (data m) b)) (r : Beta (K ·ₗ Y) S) : Beta Y S := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,p⟩ := start K x y l r
  exact descend cost y off ne (.inl rfl) p

end FrontierResearch.DuplicationGroups.Slow
