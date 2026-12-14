import FrontierResearch.FixedTraces.Record

/-! The witness at a paired output is retained BEFORE substituting any
    arguments into the surrounding binders. Its node count never changes. -/
namespace FrontierResearch.FixedTraces.Pairing
open T Recurrence Stages Put Record
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n r t : T A} {f : A} {g : B} {c d : Body} {b : Nat}

def Contact (c d : Body) (b : Nat) (f : A) (m n : T A) : Prop :=
  ∃ (D : Type) (a : D) (u v z : T D) (s t : D → T A),
    Red (out c (put c a u)) z ∧ Red (out d (put d a v)) z ∧ nodes z ≤ b ∧
    s a = var f ∧ t a = var f ∧ sub s u = m ∧ sub t v = n

theorem Contact.action (h : Contact c d b f m n) {s t : A → T B}
    (a : s f = var g) (e : t f = var g) :
    Contact c d b g (sub s m) (sub t n) := by
  obtain ⟨D,k,u,v,z,i,j,l,r,p,h1,h2,rfl,rfl⟩ := h
  refine ⟨D,k,u,v,z,fun x => sub s (i x),fun x => sub t (j x),l,r,p,?_,?_,?_,?_⟩
  · exact (congrArg (sub s) h1).trans a
  · exact (congrArg (sub t) h2).trans e
  · rw [subSub]
  · rw [subSub]

inductive Same (c d : Body) (b : Nat) : {A : Type} → A → T A → T A → Prop where
  | atom {A : Type} {f x : A} : x ≠ f → Same c d b f (var x) (var x)
  | ap {A : Type} {f : A} {m n p q : T A} : Same c d b f m n → Same c d b f p q →
      Same c d b f (m ·ₗ p) (n ·ₗ q)
  | abs {A : Type} {f : A} {m n : T (Option A)} :
      Same c d b (some f) m n → Same c d b f (lam m) (lam n)
  | hit {A : Type} {f : A} {m n : T A} :
      Contact c d b f m n → Same c d b f (var f ·ₗ m) (var f ·ₗ n)
  | first {A : Type} {f : A} {m : T A} {n : T (Option A)} :
      Same c d b f (var f ·ₗ m) (lam n)
  | last {A : Type} {f : A} {m : T (Option A)} {n : T A} :
      Same c d b f (lam m) (var f ·ₗ n)
  | bad {A : Type} {f : A} {m n : T A} : Over f m ∨ Over f n → Same c d b f m n

theorem meet (l : Reads c f m r) (p : Reads d f n r) (size : nodes r ≤ b) :
    Same c d b f m n := by
  induction l with
  | gone h _ => exact .bad (.inl h)
  | atom h =>
    cases p with
    | gone e _ => exact .bad (.inr e)
    | atom => exact .atom h
  | app _ _ left right =>
    cases p with
    | gone e _ => exact .bad (.inr e)
    | app h k =>
      rw [nodes] at size
      exact .ap (left h (by omega)) (right k (by omega))
  | lam _ ih =>
    cases p with
    | gone e _ => exact .bad (.inr e)
    | call => exact .last
    | lam h =>
      rw [nodes] at size
      exact .abs (ih h (by omega))
  | @call A f u z h =>
    cases p with
    | gone e _ => exact .bad (.inr e)
    | lam => exact .first
    | @call _ _ _ _ k =>
      exact .hit ⟨A,f,_,_,_,var,var,h,k,size,rfl,rfl,subId _,subId _⟩

theorem Same.rename (h : Same c d b f m n) (s : A → B) (a : s f = g)
    (ne : ∀ x, x ≠ f → s x ≠ g) : Same c d b g (ren s m) (ren s n) := by
  induction h generalizing B with
  | atom e => exact .atom (ne _ e)
  | ap _ _ l r => exact .ap (l s a ne) (r s a ne)
  | @abs A f m n _ ih =>
    apply Same.abs
    apply ih (Option.map s) (congrArg some a)
    intro x h
    cases x with
    | none => simp
    | some y => exact fun w => ne y (fun k => h (congrArg some k)) (Option.some.inj w)
  | hit k =>
    simp only [ren,a]
    rw [BohmSeed.renAsSub,BohmSeed.renAsSub]
    exact .hit (k.action (congrArg var a) (congrArg var a))
  | first => simp only [ren,a]; exact .first
  | last => simp only [ren,a]; exact .last
  | bad e =>
    rw [BohmSeed.renAsSub,BohmSeed.renAsSub]
    exact .bad (e.imp (fun k => k.subst (congrArg var a)) (fun k => k.subst (congrArg var a)))

theorem Same.action (h : Same c d b f m n) {s t : A → T B} (a : s f = var g)
    (e : t f = var g) (u : ∀ x, x ≠ f → Same c d b g (s x) (t x)) :
    Same c d b g (sub s m) (sub t n) := by
  induction h generalizing B with
  | atom h => exact u _ h
  | ap _ _ l r => exact .ap (l a e u) (r a e u)
  | abs _ ih =>
    apply Same.abs
    refine ih (by rw [up,a]; rfl) (by rw [up,e]; rfl) ?_
    intro x ne
    cases x with
    | none => exact .atom (by simp)
    | some y =>
      exact (u y (fun p => ne (congrArg some p))).rename some rfl
        (fun _ i w => i (Option.some.inj w))
  | hit h => simp only [sub,a,e]; exact .hit (h.action a e)
  | first => simp only [sub,a]; exact .first
  | last => simp only [sub,e]; exact .last
  | bad k => exact .bad (k.imp (fun h => h.subst a) (fun h => h.subst e))

theorem Same.plugged {u v : T (Option A)} (l : Same c d b (some f) u v)
    (r : Same c d b f m n) : Same c d b f (sub (plug m) u) (sub (plug n) v) := by
  refine l.action rfl rfl ?_
  intro x ne
  cases x with
  | none => exact r
  | some y => exact .atom (fun p => ne (congrArg some p))

end FrontierResearch.FixedTraces.Pairing
