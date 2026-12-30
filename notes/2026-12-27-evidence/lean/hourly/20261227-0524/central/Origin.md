# Origin.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Reset
open Word Tree
-- I or a term starting with at least two lambdas.
def Safe : Tree → Prop
 | lam _ (v _ 0) => True
 | lam _ (lam _ _) => True
 | _ => False

theorem safeLift {t : Tree} (h : Safe t) (n d : Nat) : Safe (lift n d t) := by
  match t with
  | lam a (v b 0) => simp [lift,Safe]
  | lam a (lam b t) => trivial
  | lam a (v b (_+1)) => exact False.elim h
  | lam a (app _ _ _) => exact False.elim h
  | app _ _ _ => exact False.elim h
  | v _ _ => exact False.elim h

theorem safeSub {t : Tree} (h : Safe t) (x : Tree) (b : Word) (d : Nat) :
    Safe (sub x b d t) := by
  match t with
  | lam a (v w 0) => simp [sub,Safe]
  | lam a (lam w t) => trivial
  | lam a (v w (_+1)) => exact False.elim h
  | lam a (app _ _ _) => exact False.elim h
  | app _ _ _ => exact False.elim h
  | v _ _ => exact False.elim h

theorem safePut {t : Tree} (h : Safe t) (x : Word) : Safe (put x t) := by
  match t with
  | lam a (v w 0) => trivial
  | lam a (lam w t) => trivial
  | lam a (v w (_+1)) => exact False.elim h
  | lam a (app _ _ _) => exact False.elim h
  | app _ _ _ => exact False.elim h
  | v _ _ => exact False.elim h

theorem safeReduce {x y : Tree} {P : Word → Prop} (h : Safe x)
    (s : Red P x y) : Safe y := by
  cases s with
  | beta => exact False.elim h
  | left => exact False.elim h
  | right => exact False.elim h
  | under a sr =>
    cases sr with
    | under => trivial
    | beta => exact False.elim h
    | left => exact False.elim h
    | right => exact False.elim h

inductive Trace : Tree → Tree → Prop
 | refl (a : Tree) : Trace a a
 | rename {a b : Tree} (n d : Nat) : Trace a b → Trace a (lift n d b)
 | supply {a b : Tree} (arg : Tree) (w : Word) (d : Nat) : Trace a b → Trace a (sub arg w d b)
 | prefixWord {a b : Tree} (w : Word) : Trace a b → Trace a (put w b)
 | inside {a b c : Tree} : Trace a b → Red (fun _ => True) b c → Trace a c

theorem keeps {a b : Tree} (s : Trace a b) (h : Safe a) : Safe b := by
  induction s with
  | refl => exact h
  | rename n d _ ih => exact safeLift ih n d
  | supply x w d _ ih => exact safeSub ih x w d
  | prefixWord w _ ih => exact safePut ih w
  | inside _ r ih => exact safeReduce ih r

-- Each literal B has a single lambda with application body.
theorem nonfree {x y : Tree} {a b c d : Word} {f g h k : Tree}
    (left : Trace x (lam a (app b f g))) (right : Trace y (lam c (app d h k))) :
    ¬(Safe x ∨ Safe y) := by
  rintro (s|s)
  · exact keeps left s
  · exact keeps right s

-- The marked operator bit at a top R on the actual application
-- cannot come from an unused number or a nested host.
theorem markedOrigin {w : Word} {g : Nat → Word} {tag : Nat}
    (ok : Nat → Prop) (dom : Supported ok w)
    (spent : ∀ i, ok i → ¬ Via (g i) [] tag)
    (seen : Via (subst g w) [false] tag) :
    ∃ i, ok i ∧ Via w [] i ∧ Via (g i) [false] tag := by
  obtain ⟨i,f,a,r,ra,eq⟩ := (factor g w _ _).mp seen
  have real := valid ok dom r
  cases f with
  | nil =>
    simp at eq
    exact ⟨i,real,r,eq.symm ▸ ra⟩
  | cons h t =>
    simp at eq
    exact (spent i real (eq.2.2 ▸ ra)).elim

#print axioms nonfree
#print axioms markedOrigin
end Reset

```
