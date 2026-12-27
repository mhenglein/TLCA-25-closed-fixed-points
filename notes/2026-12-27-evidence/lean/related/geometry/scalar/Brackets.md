# Brackets.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
/- Ordinary projection and the marked-position action give the inputs of
   these tests.  No assumptions are made on a finite bound for the
   underlying space or on the order of its permutations. -/
namespace Geometry.Brackets
set_option autoImplicit false

structure Move (A : Type) where
  go : A → A
  back : A → A
  inv : ∀ i, back (go i) = i
  inv' : ∀ i, go (back i) = i

variable {A C : Type}
def rev (p : Move A) : Move A := ⟨p.back,p.go,p.inv',p.inv⟩
def comp (p q : Move A) : Move A :=
  ⟨fun i => p.go (q.go i), fun i => q.back (p.back i),
    fun i => by rw [p.inv,q.inv], fun i => by rw [q.inv',p.inv']⟩
def bracket (p q : Move A) := comp (rev (comp q p)) (comp p q)

inductive Word (ok : Move A → Prop) : Nat → Move A → Prop where
  | start {p} : ok p → Word ok 0 p
  | pair {p q n} : Word ok n p → Word ok n q → Word ok (n+1) (bracket p q)

structure Data (A C : Type) where
  a : A
  base : A → C
  read : C → A → C
  one : ∀ i, i ≠ a → ∀ x, read x i = base i
  root : ∀ x, read x a = x
  ok : Move A → Prop

variable (d : Data A C)
def mobile (x : C) := ∃ g, d.ok g ∧ g.go d.a ≠ d.a ∧
  ∀ i, d.read x (g.go i) = d.read x i

def keeps (l : List C) (f : A → A) := ∀ i, i ≠ d.a → d.base i ∉ l →
  f i ≠ d.a ∧ d.base (f i) = d.base i
def both (l : List C) (p : Move A) := keeps d l p.go ∧ keeps d l p.back
variable {d} {l r : List C} {p q : Move A}

theorem one {x : C} {f : A → A} (h : ∀ i, d.read x (f i) = d.read x i) :
    keeps d [x] f := by
  intro i hi u
  have g := h i
  rw [d.one i hi] at g
  have b : f i ≠ d.a := by
    intro e
    rw [e,d.root] at g
    exact u (by simp [g])
  rw [d.one _ b] at g
  exact ⟨b,g⟩

theorem enlarge (e : l ⊆ r) (h : both d l p) : both d r p :=
  ⟨fun i v u => h.1 i v (fun a => u (e a)),
   fun i v u => h.2 i v (fun a => u (e a))⟩

theorem product (h : both d l p) (k : both d l q) : both d l (comp p q) := by
  constructor
  · intro i e m
    obtain ⟨u,v⟩ := k.1 i e m
    obtain ⟨a,b⟩ := h.1 _ u (by rwa [v])
    exact ⟨a,b.trans v⟩
  · intro i e m
    obtain ⟨u,v⟩ := h.2 i e m
    obtain ⟨a,b⟩ := k.2 _ u (by rwa [v])
    exact ⟨a,b.trans v⟩

theorem location (h : both d l p) (e : p.go d.a ≠ d.a) : d.base (p.go d.a) ∈ l := by
  apply Classical.byContradiction
  intro m
  exact (h.2 _ e m).1 (p.inv _)

theorem step (h : both d l p) (e : p.go d.a ≠ d.a) (k : both d r q)
    (u : q.go d.a ≠ d.a) (dis : (l++r).Nodup) :
    both d (l++r) (bracket p q) ∧ (bracket p q).go d.a ≠ d.a := by
  have hp := enlarge (r:=l++r) (by intro i hi; exact List.mem_append.mpr (.inl hi)) h
  have hq := enlarge (r:=l++r) (by intro i hi; exact List.mem_append.mpr (.inr hi)) k
  have z := product hq hp
  refine ⟨product (p:=rev (comp q p)) ⟨z.2,z.1⟩ (product hp hq),?_⟩
  have dd := (List.nodup_append.mp dis).2.2
  have a := location h e
  have b := location k u
  have w := (h.1 _ u (fun g => dd _ g _ b rfl)).2
  have v := (k.1 _ e (fun g => dd _ a _ g rfl)).2
  intro m
  have t := congrArg (comp q p).go m
  change (comp q p).go ((comp q p).back ((comp p q).go d.a)) = _ at t
  rw [Move.inv'] at t
  exact dd _ a _ b (v.symm.trans ((congrArg d.base t.symm).trans w))

theorem build (n : Nat) (l : List C) (d : Data A C)
    (hl : l.Nodup) (k : l.length = 2^n) (mob : ∀ x ∈ l, mobile d x) :
    ∃ p, Word d.ok n p ∧ both d l p ∧ p.go d.a ≠ d.a := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp at k
    | cons x xs =>
      have t : xs = [] := by simpa using k
      subst xs
      obtain ⟨g,b,c,f⟩ := mob x (by simp)
      refine ⟨g,.start b,⟨one f, one ?_⟩,c⟩
      intro i
      have u := f (g.back i)
      rwa [g.inv',eq_comm] at u
  | succ n ih =>
    rw [Nat.pow_succ] at k
    let l₁ := l.take (2^n)
    let l₂ := l.drop (2^n)
    have j : l₁ ++ l₂ = l := List.take_append_drop _ _
    have dis : (l₁++l₂).Nodup := by rwa [j]
    obtain ⟨e,b,_⟩ := List.nodup_append.mp dis
    obtain ⟨p,wp,hp,a⟩ := ih l₁ e (by rw [show l₁ = _ from rfl, List.length_take]; omega)
      (fun x hx => mob x ((List.take_sublist _ _).subset hx))
    obtain ⟨q,wq,hq,b'⟩ := ih l₂ b (by rw [show l₂ = _ from rfl, List.length_drop]; omega)
      (fun x hx => mob x ((List.drop_sublist _ _).subset hx))
    obtain ⟨d₁,d₂⟩ := step hp a hq b' dis
    rw [j] at d₁
    exact ⟨_,.pair wp wq,d₁,d₂⟩

theorem few (d : Data A C) (n : Nat)
    (solv : ∀ g, Word d.ok n g → g.go d.a = d.a)
    (l : List C) (hl : l.Nodup) (mob : ∀ x ∈ l, mobile d x) :
    l.length < 2^n := by
  apply Nat.lt_of_not_ge
  intro k
  obtain ⟨p,v,_,m⟩ := build n (l.take (2^n)) d
    (hl.sublist (List.take_sublist _ _)) (by rw [List.length_take]; omega)
    (fun x hx => mob x ((List.take_sublist _ _).subset hx))
  exact m (solv p v)

#print axioms few
end Geometry.Brackets


```
