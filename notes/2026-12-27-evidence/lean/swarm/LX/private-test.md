# private-test.lean

Historical Lean input for swarm/LX. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Canonical
namespace FrontierResearch.LX
open T WeakHead Recurrence Choices Canonical
local infixl:70 " • " => T.app
variable {A : Nat → Closed} {D X Y R : Closed} {i j : Nat} {m : Menu}

def runAt (A : Nat → Closed) (D : Closed) (n : Nat) := A n • D
def layer (m : Menu) (X : Closed) := box (inner (data m) X)
def Silent (m : Menu) (A : Nat → Closed) (D : Closed) :=
  ∀ n, ∃ b, Path (A n) (lam b) ∧ sub (plug D) b = layer m (runAt A D (n+1))

theorem dropCount {n : Nat} (t : Stages.Trace n X Y) : Red X Y := by
  induction t with
  | refl => exact .refl
  | step a _ ih => exact .step a.par ih

theorem splitAt (s : Silent m A D) (l : Red (runAt A D i) R) :
    (∃ p q, R = p • q ∧ Red (A i) p) ∨ Red (layer m (runAt A D (i+1))) R := by
  obtain ⟨b,h,e⟩ := s i
  obtain ⟨u,v,w⟩ := WeakHead.factor l
  obtain ⟨_,r⟩ := Stages.count v
  rcases Stages.cut h r with ⟨p,rfl,t,_⟩ | ⟨_,_,f⟩
  · cases w with
    | app a _ => exact .inl ⟨_,_,rfl,(dropCount t).trans a.red⟩
  · rw [e] at f
    exact .inr ((dropCount f).trans w.red)

theorem advance (s : Silent m A D) (i : Nat) :
    Beta (runAt A D i) (outer (data m) • runAt A D (i+1)) := by
  obtain ⟨b,h,e⟩ := s i
  have t := (Stages.left h D).red.sound.trans Beta.root
  rw [e] at t
  exact t.trans (Canonical.expose _ _).par.sound.symm

def O (m : Menu) := Stages.entry (data m) 0

theorem avoids (s : Silent m A D) (miss : ¬ Beta (runAt A D 0) (O m))
    (i : Nat) : ¬ Beta (runAt A D i) (O m) := by
  induction i with
  | zero => exact miss
  | succ i ih =>
    intro h
    exact ih ((advance s i).trans ((Beta.app .refl h).trans (leftChoice m 0).fixed))

theorem entryEq (m : Menu) (k : Nat) :
    Beta (Stages.entry (data m) k) (Stages.twice (data m) k) := by
    have g := leftChoice m k
    have f := rightChoice m k
    have v : Beta (inner (data m) (Stages.entry (data m) k))
        (inner (data m) (Stages.twice (data m) k)) :=
      Beta.root.symm.trans ((Links.realize _ k).trans .root)
    have z := (Canonical.expose (data m) (Stages.entry (data m) k)).par.sound.trans
      ((Beta.lam (Beta.app .refl (Factor.weaken v some))).trans
        (Canonical.expose (data m) (Stages.twice (data m) k)).par.sound.symm)
    exact g.fixed.symm.trans (z.trans f.fixed)

theorem cancelC (e : Beta (outer (data m) • X) (outer (data m) • Y)) : Beta X Y := by
  have t := (Canonical.expose (data m) X).par.sound.symm.trans
    (e.trans (Canonical.expose (data m) Y).par.sound)
  obtain ⟨_,l,r⟩ := churchRosser.mp t
  obtain ⟨_,u,v,_⟩ := Canonical.boxJoin l r
  exact (Links.injectiveIff (data m)).mpr (entryEq m) X Y (Links.sound (Links.extract u v))

theorem firstEdge {b : Nat} (miss : ¬ Beta X (O m)) (ne : X ≠ Y)
    (h : Links.Chain (data m) X Y b X Y) :
    ∃ P, Red X P ∧ Red Y P ∧ nodes P < b := by
  have a (k : Nat) : ¬ Beta X (Stages.entry (data m) k) := by
    intro u
    exact miss (u.trans ((entryEq m k).trans (.app .refl (constApply _ _))))
  have d (k : Nat) : ¬ Beta X (Stages.twice (data m) k) :=
    fun u => miss (u.trans (.app .refl (constApply _ _)))
  apply Classical.byContradiction
  intro bad
  have stay {Z P : Closed} (w : Links.Vertex (data m) X Y Z)
      (l : Red X P) (r : Red Z P) (t : nodes P < b) : Z = X := by
    cases w with
    | start => rfl
    | stop => exact (bad ⟨_,l,r,t⟩).elim
    | first k => exact (a k (l.sound.trans r.sound.symm)).elim
    | second k => exact (d k (l.sound.trans r.sound.symm)).elim
  have cross {V W : Closed} (p : Links.Chain (data m) X Y b V W) : V = X ↔ W = X := by
    induction p with
    | refl => exact Iff.rfl
    | link k =>
      exact iff_of_false (fun e => a k (e ▸ Beta.refl)) (fun e => d k (e ▸ Beta.refl))
    | join u v l r t =>
      constructor
      · rintro rfl
        exact stay v l r t
      · rintro rfl
        exact stay u r l t
    | symm _ ih => exact ih.symm
    | trans _ _ f g => exact f.trans g
  exact ne ((cross h).mp rfl).symm

theorem disjoint {i j : Nat} {R : Closed} (s : Silent m A D) (inj : ∀ i j, Beta (A i) (A j) → i = j)
    (miss : ¬ Beta (runAt A D 0) (O m)) (ne : i ≠ j)
    (l : Red (runAt A D i) R) (r : Red (runAt A D j) R) : False := by
  rcases splitAt s l with ⟨_,_,e,u⟩ | u <;> rcases splitAt s r with ⟨_,_,f,v⟩ | v
  · cases (app.inj (e.symm.trans f)).1
    exact ne (inj i j (u.sound.trans v.sound.symm))
  · obtain ⟨_,g,_⟩ := Shorten.binder v
    cases e.symm.trans g
  · obtain ⟨_,g,_⟩ := Shorten.binder u
    cases f.symm.trans g
  · obtain ⟨P,a,b,t⟩ := Canonical.boxJoin u v
    have z : runAt A D (i+1) ≠ runAt A D (j+1) := by
      intro eq
      exact ne (Nat.succ.inj (inj _ _ (by rw [(app.inj eq).1]; exact .refl)))
    obtain ⟨_,c,d,k⟩ := firstEdge (avoids s miss _) z (Links.extract a b)
    exact disjoint (i := i+1) (j := j+1) s inj miss (fun h => ne (Nat.succ.inj h)) c d
termination_by nodes R
decreasing_by exact Nat.lt_trans k t

theorem collision (s : Silent m A D) (inj : ∀ i j, Beta (A i) (A j) → i = j)
    (ne : i ≠ j) (e : Beta (runAt A D i) (runAt A D j)) : Beta (runAt A D 0) (O m) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact Classical.byContradiction fun miss => disjoint s inj miss ne l r

theorem collisionIff (s : Silent m A D) (inj : ∀ i j, Beta (A i) (A j) → i = j)
    (ne : i ≠ j) : Beta (runAt A D i) (runAt A D j) ↔ Beta (runAt A D 0) (O m) := by
  refine ⟨collision s inj ne, fun h => ?_⟩
  have allO (k : Nat) : Beta (runAt A D k) (O m) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      exact cancelC ((advance s k).symm.trans (ih.trans (leftChoice m 0).fixed.symm))
  exact (allO i).trans (allO j).symm

theorem fixedIff (s : Silent m A D) (inj : ∀ i j, Beta (A i) (A j) → i = j) :
    Fixed (outer (data m)) (runAt A D 0) ↔ Beta (runAt A D 0) (O m) := by
  constructor
  · intro h
    exact collision s inj Nat.zero_ne_one (cancelC (h.trans (advance s 0)))
  · intro h
    exact (Beta.app .refl h).trans ((leftChoice m 0).fixed.trans h.symm)

#print axioms collisionIff
#print axioms fixedIff
end FrontierResearch.LX

```
