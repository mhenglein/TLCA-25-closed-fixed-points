import FrontierResearch.DefaultAction.Machines

namespace FrontierResearch.DefaultAction.Trace
open T Slots Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open Machines
open Injective (it itAdd)
abbrev Env := Nat → Closed
def DataAt (C : Closed) (s : Env) := ∀ i, InRange C (s i)

def feed (R M : Closed) (s : Env) : List Nat → Closed → Closed
  | [], f => f
  | i::l, f => feed R M s l (push R M ·ₗ s i ·ₗ f)

def walk (M : Closed) (s : Env) : List Nat → Closed → Closed
  | [], x => x
  | i::l, x => walk M s l (M ·ₗ x ·ₗ s i)

def Accept (l : List Nat) (r : Rel) (s t : Env) := ∀ i ∈ l, r (s i) (t i)

variable {C R M a x y f g : Closed} {s t : Env} {r : Rel} {l j : List Nat}

theorem feedAlong (h : Theory r) (p : Accept l r s t) (b : r f g) :
    r (feed R M s l f) (feed R M t l g) := by
  induction l generalizing f g with
  | nil => exact b
  | cons i l ih =>
    exact ih (fun i v => p _ (List.mem_cons_of_mem _ v))
      (h.apply (context h _ (p i List.mem_cons_self)) b)

theorem walkAlong (h : Theory r) (p : Accept l r s t) (b : r x y) :
    r (walk M s l x) (walk M t l y) := by
  induction l generalizing x y with
  | nil => exact b
  | cons i l ih =>
    exact ih (fun i v => p _ (List.mem_cons_of_mem _ v))
      (h.apply (context h _ b) (p i List.mem_cons_self))

theorem append (M x : Closed) (s : Env) (l j : List Nat) :
    walk M s (l ++ j) x = walk M s j (walk M s l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem stays (u : UnitAt C R a M) (d : DataAt C s) (k : InRange C x) (l : List Nat) :
    InRange C (walk M s l x) := by
  induction l generalizing x with
  | nil => exact k
  | cons i _ ih => exact ih (u.maps _ _ k (d i))

theorem forget (u : UnitAt C R a M) (k : InRange C x) (p : ∀ i ∈ l, Beta (s i) a) :
    Beta (walk M s l x) x := by
  induction l generalizing x with
  | nil => exact .refl
  | cons i l ih =>
    have e := (Beta.app (.refl (m := M ·ₗ x)) (p i List.mem_cons_self)).trans (u.right _ k)
    exact (ih (k.transport e) (fun _ v => p _ (List.mem_cons_of_mem _ v))).trans e

theorem faithful (d : Retracts C R) (u : UnitAt C R a M) (m : DataAt C s)
    (f x : Closed) (l : List Nat) :
    Beta (read R (feed R M s l f) x) (walk M s l (read R f x)) := by
  induction l generalizing f with
  | nil => exact .refl
  | cons i l ih =>
    exact (ih _).trans (walkAlong betaTheory (fun _ _ => .refl) (readPush d u f x (m i)))

theorem neutral (u : UnitAt C R a M) (l : List Nat) (f : Closed) :
    Beta (feed R M (fun _ => a) l f) (it (blank R) l.length f) := by
  induction l generalizing f with
  | nil => exact .refl
  | cons i l ih =>
    rw [List.length_cons, Nat.add_comm, itAdd]
    exact (ih _).trans (Injective.itCongr .refl _ (.app u.uniform .refl))

/-- Data for every assignment into D. The congruence statement
    holds for all assignments, and only visits the named inputs. -/
structure Response (C M a : Closed) (l : List Nat) (q : Env → Closed) : Prop where
  adjusts : ∀ {r s t}, Theory r → Accept l r s t → r (q s) (q t)
  reset : Beta (q (fun _ => a)) a
  data : ∀ s, InRange C (q s)
  endAt : ∀ s, DataAt C s → Beta (walk M s l (q s)) (L ·ₗ q s)

def answer (R M : Closed) (l : List Nat) (n : Nat) (s : Env) :=
  root R (feed R M s l (it (blank R) n ident))

theorem build (d : Retracts C R) (u : UnitAt C R a M) (h : Frequent R a) (l : List Nat) :
    ∃ n, Response C M a l (answer R M l n) := by
  obtain ⟨m,t,b⟩ := h l.length
  let n := m - l.length
  let f := it (blank R) n ident
  refine ⟨n,?_,?_,fun _ => inside d _,?_⟩
  · intro r s v k w
    exact context k _ (context k _ (feedAlong k w (hold k f)))
  · have e : n + l.length = m := Nat.sub_add_cancel t
    unfold start at b
    rw [← e,itAdd] at b
    exact (Beta.app .refl (.app .refl (neutral u l f))).trans b
  intro s w
  let x := answer R M l n s
  have p := walkAlong (M := M) betaTheory (l := l) (s := s) (t := s)
    (fun _ _ => .refl) (idle d n (inside d (feed R M s l f)))
  exact p.symm.trans ((faithful d u w f x l).symm.trans (finishes d _))

end FrontierResearch.DefaultAction.Trace
