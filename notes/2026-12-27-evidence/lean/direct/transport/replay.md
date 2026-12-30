# replay.lean

Historical Lean input for direct/transport. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
open FrontierResearch FrontierResearch.T
namespace Replay26
-- e is a free variable reserved for a hole. Last argument is the union.
inductive Union : {A : Type} → A → T A → T A → T A → Prop where
  | left {A : Type} (e : A) (y) : Union e (var e) y (var e)
  | right {A : Type} (e : A) (x) : Union e x (var e) (var e)
  | shrink {A : Type} (e : A) (a b) :
      Union e (app (var e) a) (app (var e) b) (var e)
  | atom {A : Type} (e z : A) : Union e (var z) (var z) (var z)
  | ap {A : Type} {e : A} {a b c u v w} :
      Union e a b c → Union e u v w → Union e (app a u) (app b v) (app c w)
  | abs {A : Type} {e : A} {a b c} :
      Union (some e) a b c → Union e (lam a) (lam b) (lam c)

variable {A B : Type} {x y z : T A} {e : A}

theorem shift (h : Union e x y z) (f : A → B) :
    Union (f e) (ren f x) (ren f y) (ren f z) := by
  induction h generalizing B with
  | left => exact .left _ _
  | right => exact .right _ _
  | shrink => exact .shrink _ _ _
  | atom => exact .atom _ _
  | ap _ _ l r => exact .ap (l _) (r _)
  | abs _ ih => exact .abs (ih (Option.map f))

theorem replace (h : Union e x y z) (d : B) (f g k : A → T B)
    (hf : f e = var d) (hg : g e = var d) (hk : k e = var d)
    (hs : ∀ a, Union d (f a) (g a) (k a)) :
    Union d (sub f x) (sub g y) (sub k z) := by
  induction h generalizing B with
  | left => rw [sub,sub,hf,hk]; exact .left _ _
  | right => rw [sub,sub,hg,hk]; exact .right _ _
  | shrink =>
    simp only [sub,hf,hg,hk]
    exact .shrink _ _ _
  | atom => exact hs _
  | ap _ _ l r => exact .ap (l d f g k hf hg hk hs) (r d f g k hf hg hk hs)
  | abs _ ih =>
    apply Union.abs
    apply ih (some d) (up f) (up g) (up k)
    · rw [up,hf]; rfl
    · rw [up,hg]; rfl
    · rw [up,hk]; rfl
    · intro a
      cases a with
      | none => exact .atom _ _
      | some a => exact shift (hs a) some

theorem contract {a b c : T (Option A)} (body : Union (some e) a b c)
    (arg : Union e x y z) :
    Union e (sub (plug x) a) (sub (plug y) b) (sub (plug z) c) := by
  apply replace body e _ _ _ rfl rfl rfl
  intro i
  cases i with
  | none => exact arg
  | some => exact .atom _ _

inductive St (e : A) : List (T A) → List (T A) → List (T A) → Prop where
  | nil : St e [] [] []
  | cons {x y z xs ys zs} : Union e x y z → St e xs ys zs →
      St e (x::xs) (y::ys) (z::zs)

def bump : List (T A) → Nat
 | [] => 1
 | _::_ => 0

inductive Run : T A → List (T A) → Nat → Nat → Prop where
  | done {x xs} : Run x xs 0 0
  | push {x a xs n r} : Run x (a::xs) n r → Run (app x a) xs (n+1) r
  | pop {b a xs n r} : Run (sub (plug a) b) xs n r →
      Run (lam b) (a::xs) (n+1) (r + bump xs)

theorem noSteps {xs : List (T A)} {k : Nat} (h : Run x xs 0 k) : k = 0 := by
  cases h
  rfl

theorem replay {xs ys zs : List (T A)} {n r s : Nat}
    (h : Union e x y z) (hs : St e xs ys zs)
    (l : Run x xs (n+1) r) (q : Run y ys (n+1) s) :
    ∃ k, Run z zs n k ∧ r ≤ k+1 := by
  induction n generalizing x y z xs ys zs r s with
  | zero =>
    refine ⟨0,.done,?_⟩
    cases l with
    | push p => cases p; decide
    | pop p => rw [noSteps p, Nat.zero_add]; unfold bump; split <;> decide
  | succ n ih =>
    cases h with
    | left => cases l
    | right => cases q
    | atom => cases l
    | shrink => cases l with | push p => cases p
    | ap f a =>
      cases l with | push p =>
        cases q with | push t =>
          obtain ⟨k,w,hk⟩ := ih f (.cons a hs) p t
          exact ⟨k,.push w,hk⟩
    | abs f =>
      cases hs with
      | nil => cases l
      | cons a rest =>
        cases l with | pop p =>
          cases q with | pop t =>
            obtain ⟨k,w,hk⟩ := ih (contract f a) rest p t
            refine ⟨_,.pop w,?_⟩
            cases rest <;> simp only [bump] <;> omega
#print axioms replay
end Replay26
namespace Replay26
variable {A : Type} {x y z : T A} {e : A}

theorem trivialUnion (e : A) (x : T A) : Union e x x x := by
  induction x with
  | var => exact .atom _ _
  | app _ _ l r => exact .ap (l _) (r _)
  | lam _ ih => exact .abs (ih _)

theorem charge {xs : List (T A)} {n r : Nat} (h : Run x xs n r) : r ≤ n := by
  induction h with
  | done => exact Nat.le_refl _
  | push _ ih => omega
  | pop _ ih => unfold bump; split <;> omega

theorem takeSteps {xs : List (T A)} {n r : Nat} (h : Run x xs n r)
    (m : Nat) (bound : m ≤ n) : ∃ t, Run x xs m t := by
  induction h generalizing m with
  | done => cases bound; exact ⟨_,.done⟩
  | push _ ih =>
    cases m with
    | zero => exact ⟨_,.done⟩
    | succ m =>
      obtain ⟨t,p⟩ := ih m (by omega)
      exact ⟨_,.push p⟩
  | pop _ ih =>
    cases m with
    | zero => exact ⟨_,.done⟩
    | succ m =>
      obtain ⟨t,p⟩ := ih m (by omega)
      exact ⟨_,.pop p⟩

def Active (x : T A) := ∀ k : Nat, ∃ n r, Run x [] n r ∧ k ≤ r

theorem unionActive (h : Union e x y z) (l : Active x) (q : Active y) : Active z := by
  intro k
  obtain ⟨n,r,p,hr⟩ := l (k+1)
  have hn := charge p
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨m,s,t,hs⟩ := q (n+1)
    obtain ⟨j,u⟩ := takeSteps t (n+1) (Nat.le_trans hs (charge t))
    obtain ⟨b,v,hb⟩ := replay h .nil p u
    exact ⟨n,b,v,by omega⟩
#print axioms unionActive
end Replay26

```
