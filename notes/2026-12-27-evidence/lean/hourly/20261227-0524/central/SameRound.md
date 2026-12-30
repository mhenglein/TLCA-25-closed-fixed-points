# SameRound.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Reset
open Word Tree
def noA (z : Nat) (w : Word) : Prop := ¬Via w [true] z
theorem noAdd {z : Nat} {w u : Word} (l : noA z w) (r : noA z u) :
    noA z (cat w u) := fun h => Or.elim h l r

-- Follow one whole result of a marked firing to the end of its parallel round.
-- No contractions inside the copy. A supplying ancestor has a clean other arm.
inductive Moving (z : Nat) : Tree → Tree → Prop
 | refl (a : Tree) : Moving z a a
 | liftBy {a b : Tree} (n d : Nat) : Moving z a b → Moving z a (lift n d b)
 | add {a b : Tree} {w : Word} : Moving z a b → noA z w → Moving z a (put w b)
 | supply {a b x : Tree} {w : Word} (d : Nat) :
    Moving z a b → (¬ Via w [] z) → noA z (root x) → Moving z a (sub x w d b)

theorem cleanSub {z : Nat} {x t : Tree} {w : Word} (d : Nat)
    (binder : ¬ Via w [] z) (other : noA z (root x)) (h : noA z (root t)) :
    noA z (root (sub x w d t)) := by
  cases t with
  | app | lam => exact h
  | v u i =>
    simp only [sub]; split
    · rw [putRoot,liftRoot]
      refine noAdd (noAdd h ?_) other
      rintro ⟨l,e,hv⟩
      cases e
      exact binder hv
    · exact h

theorem cleanMoved {z : Nat} {a b : Tree} (r : Moving z a b)
    (h : noA z (root a)) : noA z (root b) := by
  induction r with
  | refl => exact h
  | liftBy _ _ _ ih => rw [liftRoot];exact ih
  | add _ w ih => rw [putRoot];exact noAdd w ih
  | supply d _ hw ht ih => exact cleanSub d hw ht ih

theorem identitySupply {z : Nat} {a b : Word} {f x t : Tree}
    (appClean : noA z a) (bodyClean : noA z (root f))
    (move : Moving z (fire a b f x) t) (seen : Via (root t) [true] z) :
    ∃ c, f = v c 0 := by
  have res : noA z (cat a (wrap false b)) := by
    refine noAdd appClean ?_
    rintro ⟨_,e,_⟩
    cases e
  have must : ¬ noA z (root (sub x b 0 f)) := by
    intro ht
    refine cleanMoved move ?_ seen
    rw [fire,putRoot]
    exact noAdd res ht
  cases f with
  | v w i =>
    cases i with
    | zero => exact ⟨w,rfl⟩
    | succ => exact (must bodyClean).elim
  | lam | app => exact (must bodyClean).elim

theorem appMoved {z : Nat} {a : Word} {f g x : Tree}
    (r : Moving z (app a f g) x) : ∃ w l t, x = app w l t := by
  induction r with
  | refl => exact ⟨_,_,_,rfl⟩
  | liftBy _ _ _ ih | add _ _ ih | supply _ _ _ _ ih =>
    obtain ⟨_,_,_,rfl⟩ := ih
    exact ⟨_,_,_,rfl⟩

#print axioms identitySupply
#print axioms appMoved
end Reset

```
