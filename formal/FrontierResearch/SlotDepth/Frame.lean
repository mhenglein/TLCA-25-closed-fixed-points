import FrontierResearch.SlotDepth.Arches

/-! A finite prefix of layers above literal W W, allowing the fields
to depend on every enclosing variable. The property lifts from Ω. -/
namespace FrontierResearch.SlotDepth.Frame
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {B : Type} {m n p : T A} {s : A → T B}

def add (u : T (Option A)) := lam (var none ·ₗ u)

inductive Prefix : {A : Type} → T A → Prop where
  | raw {A : Type} (a b : T A) : Prefix (enc a b)
  | layer {A : Type} {u : T (Option A)} : Prefix u → Prefix (add u)

inductive Intermediate : {A : Type} → T A → Prop where
  | slot {A : Type} {a b m : T A} : Shape a b m → Intermediate m
  | layer {A : Type} {u : T (Option A)} : Intermediate u → Intermediate (add u)

def Reaches (m : T A) := ∃ v, Red m v ∧ Prefix v

theorem Prefix.subst (h : Prefix m) (s : A → T B) : Prefix (sub s m) := by
  induction h generalizing B with
  | raw => exact .raw _ _
  | layer _ ih => exact .layer (ih (up s))

theorem simple (h : Ready m) : Prefix m := by
  induction h with
  | raw => exact .raw _ _
  | layer _ ih =>
    unfold Slots.wrap
    rw [renAsSub]
    exact .layer (ih.subst _)

theorem Prefix.start (h : Prefix m) : Intermediate m := by
  induction h with
  | raw => exact .slot (.raw _ _)
  | layer _ ih => exact .layer ih

theorem Intermediate.par (h : Intermediate m) (d : Par m n) : Intermediate n := by
  induction h with
  | slot v =>
    obtain ⟨_,_,_,_,k⟩ := v.move d
    exact .slot k
  | layer _ ih =>
    cases d with
    | lam p =>
      cases p with
      | app a b =>
        cases a
        exact .layer (ih b)

theorem Intermediate.follows (h : Intermediate m) (d : Red m n) : Intermediate n := by
  induction d with
  | refl => exact h
  | step w _ ih => exact ih (h.par w)

theorem finish (h : Intermediate m) : Reaches m := by
  induction h with
  | slot v =>
    obtain ⟨_,u,k⟩ := v.finish
    exact ⟨_,u,simple k⟩
  | layer _ ih =>
    obtain ⟨w,u,k⟩ := ih
    exact ⟨_,.lam (.app .refl u),.layer k⟩

theorem Reaches.move (h : Reaches m) (b : Beta n m) : Reaches n := by
  obtain ⟨_,u,k⟩ := h
  obtain ⟨_,l,r⟩ := churchRosser.mp (b.trans u.sound)
  obtain ⟨_,t,w⟩ := finish (k.start.follows r)
  exact ⟨_,l.trans t,w⟩

theorem Reaches.subst (h : Reaches m) (s : A → T B) : Reaches (sub s m) := by
  obtain ⟨_,r,k⟩ := h
  exact ⟨_,subRed s r,k.subst s⟩

theorem ofSlot (h : Carry.Has m) : Reaches m := by
  obtain ⟨_,u,k⟩ := h.ready
  exact ⟨_,u,simple k⟩

theorem sameVar (s : A → T A) (a : ∀ i, s i = var i ∨ s i = loopZero) :
    ∀ i, up s i = var i ∨ up s i = loopZero := by
  intro i
  cases i with
  | none => exact .inl rfl
  | some j =>
    rcases a j with h|h
    · left; rw [up,h]; rfl
    right; rw [up,h]; rfl

variable {t : A → T A}

theorem liftHead (h : ∀ i, t i = var i ∨ t i = loopZero) (e : sub t m = w) : m = w := by
  have r := normalUnchanged (m := m) (s := t) (t := var) (by rw [e]; rfl) (by
    intro i a
    rcases h i with p|p
    · exact p.symm
    rw [p] at a; cases a)
  rwa [subId,e] at r

theorem liftRaw (h : ∀ i, t i = var i ∨ t i = loopZero) {a b : T A}
    (e : sub t m = enc a b) : Prefix m := by
  cases m with
  | var j => rw [sub] at e; rcases h j with p|p <;> rw [p] at e <;> cases e
  | lam => cases e
  | app l v =>
    have p := (T.app.inj e).1
    cases l with
    | var j => rw [sub] at p; rcases h j with d|d <;> rw [d] at p <;> cases p
    | lam => cases p
    | app l u =>
      have q := (T.app.inj p).1
      cases l with
      | var j => rw [sub] at q; rcases h j with d|d <;> rw [d] at q <;> cases q
      | lam => cases q
      | app x y =>
        obtain ⟨v,k⟩ := T.app.inj q
        rw [liftHead h v,liftHead h k]
        exact .raw _ _

theorem Prefix.lift (h : Prefix n) (a : ∀ i, t i = var i ∨ t i = loopZero)
    (e : sub t m = n) : Prefix m := by
  induction h with
  | raw => exact liftRaw a e
  | layer _ ih =>
    cases m with
    | var j => rw [sub] at e; rcases a j with d|d <;> rw [d] at e <;> cases e
    | app => cases e
    | lam b =>
      have p := T.lam.inj e
      cases b with
      | var j => rw [sub] at p; rcases sameVar t a j with d|d <;> rw [d] at p <;> cases p
      | lam => cases p
      | app u v =>
        obtain ⟨k,g⟩ := T.app.inj p
        have w : u = var none := by
          cases u with
          | var j =>
            rw [sub] at k
            rcases sameVar t a j with d|d <;> rw [d] at k
            · exact k
            cases k
          | _ => cases k
        rw [w]
        exact .layer (ih (sameVar t a) g)

theorem lift (m : T A) (h : Reaches (sub test m)) : Reaches m := by
  obtain ⟨_,r,k⟩ := h
  obtain ⟨_,d,e⟩ := Probes.pullRed (s := test) (fun _ => .inr rfl) r
  exact ⟨_,d,k.lift (fun _ => .inr rfl) e⟩

end FrontierResearch.SlotDepth.Frame
