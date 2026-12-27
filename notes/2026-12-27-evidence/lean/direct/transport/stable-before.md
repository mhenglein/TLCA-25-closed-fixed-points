# stable-before.lean

Historical Lean input for direct/transport. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

namespace Check26
open D26 Replay26 FrontierResearch.WeakHead
variable {A : Type} {x y z : T A} {xs : List (T A)}

def hits (x : T A) (xs : List (T A)) (k : Nat) :=
  ∃ n r, Run x xs n r ∧ k ≤ r

theorem unpush {k : Nat} : hits (app x y) xs k ↔ hits x (y::xs) k := by
  constructor
  · rintro ⟨_,_,p,r⟩
    cases p with
    | done => exact ⟨_,_,.done,r⟩
    | push p => exact ⟨_,_,p,r⟩
  · rintro ⟨_,_,p,r⟩
    exact ⟨_,_,.push p,r⟩

theorem backward (h : Head x y) (k : Nat) (p : hits y xs k) : hits x xs k := by
  induction h generalizing xs with
  | root =>
    obtain ⟨_,_,w,v⟩ := p
    exact ⟨_,_,.push (.pop w),by omega⟩
  | left _ ih => exact unpush.mpr (ih (unpush.mp p))

theorem forward (h : Head x y) (k : Nat) (p : hits x xs (k+1)) : hits y xs k := by
  induction h generalizing xs with
  | root =>
    obtain ⟨_,_,w,v⟩ := unpush.mp p
    cases w with
    | done => omega
    | pop u =>
      refine ⟨_,_,u,?_⟩
      unfold bump at v
      split at v <;> omega
  | left _ ih => exact unpush.mpr (ih (unpush.mp p))

theorem onward (p : Path x y) (a : Active x) : Active y := by
  induction p with
  | refl => exact a
  | step h _ ih => exact ih (fun k => forward h k (a (k+1)))

def pile (x : T A) : List (T A) → T A
  | [] => x
  | h::t => pile (app x h) t

theorem stack (p : Red x y) (l : List (T A)) : Red (pile x l) (pile y l) := by
  induction l generalizing x y with
  | nil => exact p
  | cons _ _ ih => exact ih (p.app .refl)

def Opens (x : T A) := ∃ b, Red x (lam b)

theorem opened {n r : Nat} (p : Run x xs n r) (pos : 0 < r)
    (l : List (T A)) (a : T A) (he : xs = l ++ [a]) : Opens (pile x l) := by
  induction p generalizing l with
  | done => omega
  | push _ ih => exact ih pos (_::l) (by rw [he]; rfl)
  | pop w ih =>
    cases l with
    | nil => exact ⟨_,.refl⟩
    | cons h t =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      rw [he] at pos
      have emptyFee : Replay26.bump (t ++ [a]) = 0 := by cases t <;> rfl
      rw [emptyFee] at pos
      obtain ⟨b,hb⟩ := ih pos t he
      exact ⟨b,(stack (.step (.root (.refl _) (.refl _)) .refl) t).trans hb⟩

def Good (x : T A) := ∀ y, Red x y → ∃ f a, y = app f a ∧ Opens f

theorem belowLam {b : T (Option A)} (p : Red (lam b) x) : ∃ t, x = lam t := by
  obtain ⟨_,q,s⟩ := factor p
  cases q with
  | refl => cases s; exact ⟨_,rfl⟩
  | step h _ => cases h

theorem good (act : Active x) : Good x := by
  intro y h
  obtain ⟨_,p,b⟩ := factor h
  have t := onward p act
  cases b with
  | var =>
    obtain ⟨_,_,w,v⟩ := t 1
    cases w; omega
  | lam =>
    obtain ⟨_,_,w,v⟩ := t 1
    cases w; omega
  | app l _ =>
    obtain ⟨_,_,w,v⟩ := unpush.mp (show hits _ [] 1 from t 1)
    obtain ⟨_,o⟩ := opened w v [] _ rfl
    obtain ⟨_,r,s⟩ := l.confluent o
    obtain ⟨_,rfl⟩ := belowLam s
    exact ⟨_,_,rfl,_,r⟩

theorem alive (g : Good x) : Active x := by
  intro k
  induction k generalizing x with
  | zero => exact ⟨_,_,.done,by decide⟩
  | succ k ih =>
    obtain ⟨f,a,rfl,b,r⟩ := g x .refl
    obtain ⟨_,p,t⟩ := factor r
    cases t with
    | lam =>
      have tail : Red (app f a) _ :=
        (p.red.app (Red.refl (m:=a))).trans (.step (.root (.refl _) (.refl _)) .refl)
      obtain ⟨_,_,w,v⟩ := ih (fun y z => g y (tail.trans z))
      apply unpush.mpr
      have back {u v : T A} (q : Path u v) (h : hits v [a] (k+1)) : hits u [a] (k+1) := by
        induction q with
        | refl => exact h
        | step l _ ih => exact backward l _ (ih h)
      exact back p ⟨_,_,.pop w,Nat.succ_le_succ v⟩

theorem stable : Stable A := by
  intro a b h k
  exact alive (fun y z => good k y (.step h z))

theorem commonPattern (p q : P A) (e : A)
    (a : Good (inert e p)) (b : Good (inert e q))
    (eq : Beta (get true p) (get true q)) :
    ∃ r : P A, Red (get false p) (get true r) ∧
        Red (get false q) (get false r) ∧ Good (inert e r) := by
  obtain ⟨r,x,y,z⟩ := coincidence stable p q e (alive a) (alive b) eq
  exact ⟨r,x,y,good z⟩
#print axioms commonPattern
#check commonPattern
end Check26

```
