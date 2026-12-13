import FrontierResearch.FixedDescent.Live

/-! One free variable per group, even when several groups have the same tag.
    When the source contracts a marked seed, expose a new layer at that
    occurrence. A substitution step copies or discards the colour with it. -/
namespace FrontierResearch.DuplicationGroups.Copies
open T Factor BohmSeed Bohm Generator AllPoints Probes FiniteIterates
local infixl:70 " ·ₗ " => T.app
variable {A B D : Type} {e : Program} {f : A → Option Nat}
variable {s : A → T B} {u : A → T D} {a : T A} {m : T B}

def Inst (e : Program) (f : A → Option Nat) (s : A → T B) :=
  ∀ x, (f x = none ∧ ∃ y, s x = var y) ∨ (∃ i, f x = some i ∧ s x = seed e i)

def Law (e : Program) (f : A → Option Nat) (u : A → T D) :=
  ∀ x i, f x = some i → Beta (u x) (layer e i (u x))

def lift (f : A → Option Nat) : Option A → Option Nat
  | none => none
  | some x => f x

theorem instUp (h : Inst e f s) : Inst e (lift f) (up s) := by
  intro x
  cases x with
  | none => exact .inl ⟨rfl,_,rfl⟩
  | some x =>
    rcases h x with ⟨p,y,r⟩ | ⟨i,p,r⟩
    · exact .inl ⟨p,some y,by rw [up,r]; rfl⟩
    · exact .inr ⟨i,p,by rw [up,r,seedRen]⟩

theorem operator (h : Inst e f s) {b : T (Option B)} (p : sub s a = lam b) :
    ∃ c, a = lam c := by
  cases a with
  | lam => exact ⟨_,rfl⟩
  | app => contradiction
  | var x =>
    rw [sub] at p
    rcases h x with ⟨_,_,r⟩ | ⟨_,_,r⟩ <;> rw [r] at p <;> cases p

/-- Before any parallel step, distinguish the occurrences being unfolded
    from the ones left alone. Forgetting this split gives the old template. -/
theorem splitStep {r : D → A} {v : D → T A} (h : Inst e f s)
    (keep : ∀ x, ∃ y, r y = x ∧ v y = var x)
    (grow : ∀ x i, f x = some i → ∃ y, r y = x ∧ v y = layer e i (var x))
    (p : Par (sub s a) m) :
    ∃ (b : T A) (t : T D), sub s b = m ∧ ren r t = a ∧ Par (sub v t) b := by
  induction a generalizing B D with
  | var x =>
    obtain ⟨y,d,g⟩ := keep x
    rw [sub] at p
    rcases h x with ⟨_,z,w⟩ | ⟨i,l,w⟩
    · rw [w] at p
      cases p
      exact ⟨var x,var y,w,congrArg var d,by rw [sub,g]; exact .refl _⟩
    rw [w] at p
    have hn := halfNormal (A := B) e i
    cases p with
    | app a b =>
      rw [normalRigid hn a,normalRigid hn b]
      exact ⟨var x,var y,w,congrArg var d,by rw [sub,g]; exact .refl _⟩
    | root a b =>
      have bod : normal (layer e i (var (none : Option B) ·ₗ var none)) = true := hn
      rw [normalRigid bod a,normalRigid hn b,layerSub]
      obtain ⟨z,d,g⟩ := grow x i l
      exact ⟨layer e i (var x),var z,by rw [layerSub,sub,w]; rfl,
        congrArg var d,by rw [sub,g]; exact .refl _⟩
  | lam _ ih =>
    cases p with
    | lam q =>
      have k : ∀ x, ∃ y, Option.map r y = x ∧ up v y = var x := by
        rintro (_|x)
        · exact ⟨none,rfl,rfl⟩
        obtain ⟨y,d,g⟩ := keep x
        exact ⟨some y,congrArg some d,by rw [up,g]; rfl⟩
      have l : ∀ x i, lift f x = some i →
          ∃ y, Option.map r y = x ∧ up v y = layer e i (var x) := by
        rintro (_|x) i l
        · cases l
        obtain ⟨y,d,g⟩ := grow x i l
        refine ⟨some y,congrArg some d,?_⟩
        rw [up,g,renAsSub,layerSub]; rfl
      obtain ⟨b,t,y,z,w⟩ := ih (instUp h) k l q
      exact ⟨lam b,lam t,congrArg lam y,congrArg lam z,.lam w⟩
  | app a b ih jh =>
    rw [sub] at p
    generalize eq : sub s a = t at p
    cases p with
    | app p q =>
      rw [← eq] at p
      obtain ⟨c,u,y,z,k⟩ := ih h keep grow p
      obtain ⟨d,w,y',z',k'⟩ := jh h keep grow q
      exact ⟨app c d,app u w,by rw [sub,y,y'],by rw [ren,z,z'],.app k k'⟩
    | root p q =>
      obtain ⟨_,rfl⟩ := operator h eq
      have l := Par.lam p
      rw [← eq] at l
      obtain ⟨c,u,y,z,k⟩ := ih h keep grow l
      obtain ⟨d,w,y',z',k'⟩ := jh h keep grow q
      obtain ⟨b,rfl⟩ := operator h y
      have l := T.lam.inj y
      refine ⟨sub (plug d) b,app u w,by rw [contractSub,l,y'],by rw [ren,z,z'],?_⟩
      cases u with
      | var | app => contradiction
      | lam u => cases k with | lam t => exact .root t k'

def expand (e : Program) (j : Nat → Nat) (y : Nat × Bool) : T Nat :=
  if y.2 then layer e (j y.1) (var y.1) else var y.1

theorem separate {j : Nat → Nat} {s : Nat → T B} {a : T Nat}
    (h : Inst e (fun k => some (j k)) s) (p : Par (sub s a) m) :
    ∃ (b : T Nat) (t : T (Nat × Bool)), sub s b = m ∧ ren Prod.fst t = a ∧
      Par (sub (expand e j) t) b := by
  apply splitStep h (fun x => ⟨(x,false),rfl,rfl⟩) _ p
  intro x i hi
  cases Option.some.inj hi
  exact ⟨(x,true),rfl,rfl⟩

variable {j : Nat → Nat} {s : Nat → T B} {a : T Nat}

theorem one (h : Inst e (fun k => some (j k)) s) (p : Par (sub s a) m) :
    ∃ b, sub s b = m ∧ ∀ u : Nat → Closed, Law e (fun k => some (j k)) u →
      Beta (sub u a) (sub u b) := by
  obtain ⟨b,t,y,rfl,k⟩ := separate h p
  refine ⟨_,y,?_⟩
  intro u law
  apply Beta.trans _ (k.subst (s := u) (fun _ => .refl _)).sound
  rw [subRen,subSub]
  apply betaSub
  rintro ⟨x,_|_⟩
  · exact .refl
  · simp only [expand,if_true,layerSub,sub]
    exact law _ _ rfl

theorem follow (h : Inst e (fun k => some (j k)) s) (p : Red (sub s a) m) :
    ∃ b, sub s b = m ∧ ∀ u : Nat → Closed, Law e (fun k => some (j k)) u →
      Beta (sub u a) (sub u b) := by
  generalize eq : sub s a = t at p
  induction p generalizing a with
  | refl => exact ⟨_,eq,fun _ _ => .refl⟩
  | step p _ ih =>
    rw [← eq] at p
    obtain ⟨_,r,w⟩ := one h p
    obtain ⟨_,l,k⟩ := ih r
    exact ⟨_,l,fun u d => (w u d).trans (k u d)⟩

end FrontierResearch.DuplicationGroups.Copies
