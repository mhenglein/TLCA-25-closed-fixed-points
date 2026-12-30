# LiveBinder.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Reset
open Word Tree

def Miss (j : Nat) : Tree → Prop
 | v _ i => i ≠ j
 | lam _ t => Miss (j+1) t
 | app _ f x => Miss j f ∧ Miss j x

theorem missPut {t : Tree} {j : Nat} (h : Miss j t) (w : Word) :
    Miss j (put w t) := by cases t <;> exact h

theorem missLift (t : Tree) (n d j : Nat)
    (below : j < d → Miss j t)
    (above : d+n ≤ j → Miss (j-n) t) :
    Miss j (lift n d t) := by
  induction t generalizing d j with
  | v w i =>
    simp only [Miss,lift] at *
    split <;> omega
  | lam _ f ih =>
    simp only [Miss,lift] at *
    apply ih
    · intro h; exact below (by omega)
    · intro h; rw [show j+1-n=j-n+1 by omega];exact above (by omega)
  | app _ f x l r =>
    simp only [Miss,lift] at *
    exact ⟨l _ _ (fun h => (below h).1) (fun h => (above h).1),
           r _ _ (fun h => (below h).2) (fun h => (above h).2)⟩

theorem missSub (t x : Tree) (w : Word) (d j : Nat)
    (body : Miss (if j<d then j else j+1) t)
    (arg : d ≤ j → Miss (j-d) x) :
    Miss j (sub x w d t) := by
  induction t generalizing d j with
  | v _ i =>
    simp only [sub]; split
    · exact missPut (missLift _ _ _ _ (by omega) (fun h => arg (by omega))) _
    · simp only [Miss] at *
      split <;> split at body <;> omega
  | lam _ _ ih =>
    simp only [Miss,sub] at *
    apply ih
    · rw [show (if j+1<d+1 then j+1 else j+1+1) =
            (if j<d then j else j+1)+1 by split <;> split <;> omega]
      exact body
    · intro h; rw [Nat.add_sub_add_right];exact arg (by omega)
  | app _ f x l r => exact ⟨l _ _ body.1 arg,r _ _ body.2 arg⟩

theorem missRed {t u : Tree} {P : Word → Prop} (r : Red P t u) {j : Nat}
    (h : Miss j t) : Miss j u := by
  induction r generalizing j with
  | beta a b f x _ =>
    rw [fire];apply missPut
    apply missSub
    · simpa only [Nat.not_lt_zero, if_false] using (show Miss (j+1) f from h.1)
    · intro _;exact h.2
  | left _ _ _ ih => exact ⟨ih h.1,h.2⟩
  | right _ _ _ ih => exact ⟨h.1,ih h.2⟩
  | under _ _ ih => exact ih h

theorem vacuous {b : Word} {f x : Tree} (r : Trace (lam b f) x)
    (h : Miss 0 f) : ∃ w g, x = lam w g ∧ Miss 0 g := by
  induction r with
  | refl => exact ⟨_,_,rfl,h⟩
  | rename n d _ ih =>
    obtain ⟨_,g,rfl,hg⟩ := ih
    exact ⟨_,_,rfl,missLift g n (d+1) 0 (fun _ => hg) (by omega)⟩
  | supply y w d _ ih =>
    obtain ⟨_,g,rfl,hg⟩ := ih
    exact ⟨_,_,rfl,missSub g y w (d+1) 0 hg (by omega)⟩
  | prefixWord _ _ ih =>
    obtain ⟨_,_,rfl,hg⟩ := ih; exact ⟨_,_,rfl,hg⟩
  | inside _ red ih =>
    obtain ⟨_,_,rfl,hg⟩ := ih
    cases red with
    | under _ sr => exact ⟨_,_,rfl,missRed sr hg⟩

-- A projected operator with a nonvacuous application body.
theorem activeSupply {a b c d : Word} {f u v x t : Tree} {z : Nat}
    (op : Trace (lam b f) (lam c (app d u v))) (used : ¬ Miss 0 (app d u v))
    (move : Moving z (fire a b f x) t) :
    (¬ Miss 0 f) ∧ (∃ h l r, f = app h l r) ∧ (∃ h l r, t = app h l r) := by
  have hf : ¬ Miss 0 f := by
    intro m
    obtain ⟨_,_,e,hm⟩ := vacuous op m
    cases e
    exact used hm
  refine ⟨hf,?_⟩
  cases f with
  | lam => exact (nonfree op op (.inl trivial)).elim
  | v _ i =>
    cases i with
    | zero => exact (nonfree op op (.inl trivial)).elim
    | succ => exact (hf (Nat.succ_ne_zero _)).elim
  | app => exact ⟨⟨_,_,_,rfl⟩,appMoved move⟩

#print axioms vacuous
#print axioms activeSupply
end Reset

```
