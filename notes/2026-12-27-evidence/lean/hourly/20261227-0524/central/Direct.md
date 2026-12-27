# Direct.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Reset
open Tree Word
def root : Tree → Word
 | v w _ | lam w _ | app w _ _ => w

def AtNodes (Q : Tree → Prop) : Tree → Prop
 | v w i => Q (v w i)
 | lam w t => Q (lam w t) ∧ AtNodes Q t
 | app w t s => Q (app w t s) ∧ AtNodes Q t ∧ AtNodes Q s

variable (tag : Nat) (source : Tree)
def AtRoot (x : Tree) := Via (root x) [] tag → Trace source x
abbrev Tracked (x : Tree) := AtNodes (AtRoot tag source) x

theorem rootAt {t : Tree} (h : Tracked tag source t) : AtRoot tag source t := by
  cases t with
  | v => exact h
  | lam => exact h.1
  | app => exact h.1

theorem pass {t s : Tree} (step : Trace t s)
    (h : Tracked tag source t) (same : ∀ i, Via (root s) [] i → Via (root t) [] i) :
    AtRoot tag source s := by
  have compose {x y : Tree} (r : Trace x y) (a : Trace source x) : Trace source y := by
    induction r with
    | refl => exact a
    | rename n d _ ih => exact .rename n d ih
    | supply z b d _ ih => exact .supply z b d ih
    | prefixWord w _ ih => exact .prefixWord w ih
    | inside _ red ih => exact .inside ih red
  exact fun v => compose step (rootAt tag source h (same tag v))

theorem liftRoot (n d : Nat) (t : Tree) : root (lift n d t) = root t := by cases t <;> rfl

theorem trackLift (n d : Nat) {t : Tree} (h : Tracked tag source t) :
    Tracked tag source (lift n d t) := by
  have top (s : Tree) (d : Nat) (tr : Tracked tag source s) :
      AtRoot tag source (lift n d s) :=
    pass tag source (.rename n d (.refl s)) tr (by rw [liftRoot];exact fun _ v => v)
  induction t generalizing d with
  | v => exact top _ _ h
  | lam _ _ ih => exact ⟨top _ _ h,ih _ h.2⟩
  | app _ _ _ l r => exact ⟨top _ _ h,l _ h.2.1,r _ h.2.2⟩

theorem putRoot (w : Word) (t : Tree) : root (put w t) = cat w (root t) := by
  cases t <;> rfl

theorem trackPut (w : Word) {t : Tree} (h : Tracked tag source t)
    (new : Via w [] tag → Trace source (put w t)) :
    Tracked tag source (put w t) := by
  have top : AtRoot tag source (put w t) := by
    unfold AtRoot; rw [putRoot,Via]
    exact fun v => v.elim new (fun r => .prefixWord w (rootAt tag source h r))
  cases t with
  | v => exact top
  | lam => exact ⟨top,h.2⟩
  | app => exact ⟨top,h.2.1,h.2.2⟩

theorem noWrap {w b : Word} {k : Bool} (h : Via (cat w (wrap k b)) [] tag) :
    Via w [] tag := by
  rcases h with h | ⟨l,e,_⟩
  · exact h
  · cases e

theorem trackSub (b : Word) {x : Tree} (hx : Tracked tag source x)
    (d : Nat) {t : Tree} (h : Tracked tag source t) :
    Tracked tag source (sub x b d t) := by
  induction t generalizing d with
  | v w i =>
    have get (a : Via w [] tag) := Trace.supply x b d (rootAt tag source h a)
    simp only [sub] at get ⊢
    split <;> rename_i eq
    · simp [eq] at get
      exact trackPut tag source _ (trackLift tag source d 0 hx) (fun v => get (noWrap tag v))
    · simp [eq] at get
      exact get
  | lam w t ih =>
    exact ⟨fun v => .supply x b d (h.1 v),ih _ h.2⟩
  | app w f t ih jh =>
    exact ⟨fun v => .supply x b d (h.1 v),ih _ h.2.1,jh _ h.2.2⟩

theorem trackStep {x y : Tree} (r : Red (fun _ => True) x y)
    (h : Tracked tag source x) : Tracked tag source y := by
  induction r with
  | beta a b f x _ =>
    exact trackPut tag source _ (trackSub tag source b h.2.2 0 h.2.1.2)
      (fun v => .inside (h.1 (noWrap tag v)) (.beta _ _ _ _ trivial))
  | under a r ih => exact ⟨fun v => .inside (h.1 v) (.under a r),ih h.2⟩
  | left a t r ih => exact ⟨fun v => .inside (h.1 v) (.left a t r),ih h.2.1,h.2.2⟩
  | right a t r ih => exact ⟨fun v => .inside (h.1 v) (.right a t r),h.2.1,ih h.2.2⟩

theorem directSource {x y : Tree} (r : Star (fun _ => True) x y)
    (h : Tracked tag source x) : Tracked tag source y := by
  induction r with
  | refl => exact h
  | snoc _ r ih => exact trackStep tag source r ih

#print axioms directSource
end Reset

namespace Reset
open Tree
theorem lambdaKept {x : Tree} {a : Word} {body : Tree}
    (h : Trace (lam a body) x) : ∃ w t, x = lam w t := by
  induction h with
  | refl => exact ⟨_,_,rfl⟩
  | rename _ _ _ ih => obtain ⟨_,_,rfl⟩ := ih; exact ⟨_,_,rfl⟩
  | supply _ _ _ _ ih => obtain ⟨_,_,rfl⟩ := ih; exact ⟨_,_,rfl⟩
  | prefixWord _ _ ih => obtain ⟨_,_,rfl⟩ := ih; exact ⟨_,_,rfl⟩
  | inside _ red ih =>
    obtain ⟨_,_,rfl⟩ := ih
    cases red
    exact ⟨_,_,rfl⟩
#print axioms lambdaKept
end Reset

```
