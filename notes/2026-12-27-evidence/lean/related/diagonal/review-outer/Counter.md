# Counter.lean

Historical Lean input for related/diagonal/review-outer. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
namespace Sharp
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
local infixl:70 " @@ " => T.app
variable {A B : Type} {q n x v : Closed}

def C : T A := lam (lam (var none))
def out (q n v : Closed) := lam (ren some q @@ (var none @@ (ren some n @@ ren some v)))
def op (q n : Closed) := lam (lam (ren some (ren some q) @@ (var none @@
    (ren some (ren some n) @@ (var (some none) @@ C)))))

theorem un (q n x : Closed) : Beta (op q n @@ x) (out q n (x @@ C)) := by
  apply Beta.trans Beta.root
  have e (w : Closed) : sub (up (plug x)) (ren some (ren some w)) = ren some w := by
    rw [subRen,subRen]
    change sub (fun y => var (some y)) w = _
    exact (subRen w some var).symm.trans (subId _)
  simp only [out,sub,e,up,plug,ren]
  exact .refl

theorem ignore (q n v : Closed) : Beta (out q n v @@ C) (q @@ ident) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug]
  exact .app .refl (constApply ident _)

theorem one (q n : Closed) : Unique (op q n) := by
  have pin (x : Closed) (f : Fixed (op q n) x) : Beta (x @@ C) (q @@ ident) :=
    (Beta.app (f.symm.trans (un q n x)) .refl).trans (ignore q n _)
  have eq (x y : Closed) (f : Fixed (op q n) x) (g : Fixed (op q n) y) : Beta x y := by
    have d := (pin x f).trans (pin y g).symm
    obtain ⟨_,u,v⟩ := churchRosser.mp d
    have t : Beta (ren some (x @@ C)) (ren some (y @@ C)) :=
      (Red.map (fun h => h.rename some) u).sound.trans
        (Red.map (fun h => h.rename some) v).sound.symm
    apply (f.symm.trans (un _ _ _)).trans
    apply Beta.trans _ ((un _ _ _).symm.trans g)
    exact .lam (.app .refl (.app .refl (.app .refl t)))
  exact ⟨_,pointFixed _, fun y f => eq _ _ f (pointFixed _)⟩

def G : T A := lam (lam (var (some none) @@ var (some none) @@ var none @@ C))
def Z (t : T A) := G @@ G @@ t
theorem test (t : T A) : Beta (Z t) (Z t @@ C) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  exact Beta.root
#print axioms one
#print axioms test

mutual
inductive P : {A : Type} → T A → Prop where
  | start {A : Type} : P ((G : T A) @@ G)
  | abs {A : Type} {v : T (Option A)} : Tag (var (none : Option A)) v → P (lam (v @@ C))
inductive Tag : {A : Type} → T A → T A → Prop where
  | head {A : Type} {p t : T A} : P p → Tag t (p @@ t)
  | more {A : Type} {u t : T A} : Tag t u → Tag t (u @@ C)
end
variable {p t v w u : T A}
theorem plugTag (h : Tag t v) (s : A → T B) : Tag (sub s t) (sub s v) := by
  refine Tag.rec (motive_1 := fun {A} p _ => ∀ {D : Type} (r : A → T D), P (sub r p))
    (motive_2 := fun {A} t v _ => ∀ {D : Type} (r : A → T D), Tag (sub r t) (sub r v))
    ?_ ?_ ?_ ?_ h s
  · intro _ _ _; exact .start
  · intro _ _ _ ih _ r; exact .abs (ih (up r))
  · intro _ _ _ _ ih _ r; exact .head (ih r)
  · intro _ _ _ _ ih _ r; exact .more (ih r)

theorem c0 : Rigid (C : T A) := rigidLam (rigidLam (by intro _ h; cases h; rfl))

theorem snug (f : Rigid p) (e : ∀ b, p ≠ lam b) (g : Rigid v) : Rigid (p @@ v) := by
  intro _ h
  cases h with
  | app a b => rw [f a,g b]
  | root => exact (e _ rfl).elim

theorem stuck (x : A) : Rigid (var x) := by intro _ h; cases h; rfl

theorem body : Rigid (lam ((var (some (none : Option A))) @@ var (some none) @@
                                      var none @@ C)) := by
  exact rigidLam (snug (snug (snug (stuck _) (by simp) (stuck _)) (by simp)
    (stuck _)) (by simp) c0)

theorem keepC (h : Tag t v) (d : Par (v @@ C) w) : ∃ u, w = u @@ C ∧ Par v u := by
  cases d with
  | app a b => exact ⟨_,by rw [c0 b],a⟩
  | root => cases h

def Stable (p : T A) := (∀ {w}, Par p w → P w) ∧
                         ∀ {t w}, Rigid t → Par (p @@ t) w → Tag t w

theorem carried (a : Tag t v) (e : Rigid t) (d : Par v w) : Tag t w := by
  refine Tag.rec (motive_1 := fun p _ => Stable p)
    (motive_2 := fun t v _ => Rigid t → ∀ {w}, Par v w → Tag t w)
    ?_ ?_ ?_ ?_ a e d
  · intro A
    have step {w : T A} (r : Par (G @@ G) w) : P w := by
      cases r with
      | app l r => rw [rigidLam body l,rigidLam body r]; exact .start
      | root l r => rw [body l,rigidLam body r]; exact .abs (.head .start)
    refine ⟨fun h => step h,?_⟩
    intro x w rx r
    cases r with
    | app l b => rw [rx b]; exact .head (step l)
  · intro A v h ih
    have step {w : T (Option A)} (r : Par (v @@ C) w) :
        ∃ v', w = v' @@ C ∧ Tag (var none) v' := by
      obtain ⟨_,rfl,u⟩ := keepC h r
      exact ⟨_,rfl,ih (stuck _) u⟩
    constructor
    · intro w q
      cases q with
      | lam r =>
        obtain ⟨_,rfl,u⟩ := step r
        exact .abs u
    · intro x w rx r
      cases r with
      | app l b =>
        cases l with
        | lam q =>
          obtain ⟨_,rfl,u⟩ := step q
          rw [rx b]
          exact .head (.abs u)
      | root l b =>
        obtain ⟨_,rfl,u⟩ := step l
        rw [rx b]
        exact .more (plugTag u (plug x))
  · intro _ _ _ _ ih z _ l; exact ih.2 z l
  · intro _ _ _ h ih z _ l
    obtain ⟨_,rfl,u⟩ := keepC h l
    exact .more (ih z u)

theorem fromZ (e : Rigid t) (r : Red (Z t) u) : Tag t u := by
  suffices ∀ {w}, Red w u → Tag t w → Tag t u from this r (.head .start)
  intro w k
  clear r
  induction k with
  | refl => exact id
  | step a _ ih => exact fun h => ih (carried h e a)

theorem noLam (e : Rigid t) (b : T (Option A)) (r : Red (Z t) (lam b)) : False := by
  cases fromZ e r

theorem noP (a : P p) (b : Tag t p) : False := by
  cases a with
  | abs => cases b
  | start =>
    cases b with
    | head h => unfold G at h; cases h

theorem uniqueTag (a : Tag t v) (b : Tag u v) : t = u := by
  induction a using Tag.rec (motive_1 := fun _ _ => True) with
  | start => trivial
  | abs => trivial
  | head h _ =>
    cases b with
    | head => rfl
    | more g => exact (noP h g).elim
  | more h ih =>
    cases b with
    | head g => exact (noP g h).elim
    | more g => exact ih g

theorem distinct (e : Rigid t) (f : Rigid u) (k : Beta (Z t) (Z u)) : t = u := by
  obtain ⟨_,l,r⟩ := churchRosser.mp k
  exact uniqueTag (fromZ e l) (fromZ f r)

theorem infiniteTests : ∃ seq : Nat → Closed,
    (∀ i, Beta (seq i @@ C) (seq i)) ∧ (∀ i b, ¬ Red (seq i) (lam b)) ∧
    ∀ i j, Beta (seq i) (seq j) → i = j := by
  have a (i) : Rigid (witness i) := rigidLam (rigidSpine _ _)
  exact ⟨fun i => Z (witness i),fun _ => (test _).symm,fun i => noLam (a i),
    fun i j h => witnessDistinct i j (by rw [distinct (a i) (a j) h]; exact .refl)⟩

#print axioms infiniteTests
end Sharp

```
