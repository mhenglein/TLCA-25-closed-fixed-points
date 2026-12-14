import FrontierResearch.OpenFixedEquations.Runs

/-! Replacing separately chosen occurrences of Ω by applications of k.
Only the original term has to simulate a reduction. -/
namespace FrontierResearch.SlotEvaluation.Change
open T Factor BohmSeed Bohm Recurrence Probes Slots
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {B : Type} {a b c d m n t f g : T A}

inductive Edit : {A : Type} → T A → T A → T A → Prop where
  | v {A : Type} {k : T A} (x : A) : Edit k (var x) (var x)
  | mark {A : Type} (k t : T A) : Edit k loopZero (k ·ₗ t)
  | ap {A : Type} {k a b c d : T A} :
      Edit k a c → Edit k b d → Edit k (a ·ₗ b) (c ·ₗ d)
  | bind {A : Type} {k : T A} {a b : T (Option A)} :
      Edit (ren some k) a b → Edit k (lam a) (lam b)

theorem Edit.refl (k m : T A) : Edit k m m := by
  induction m with
  | var x => exact .v x
  | app _ _ l r => exact .ap (l k) (r k)
  | lam _ ih => exact .bind (ih _)

theorem Edit.rename (e : Edit f m n) (r : A → B) :
    Edit (ren r f) (ren r m) (ren r n) := by
  induction e generalizing B with
  | v => exact .v _
  | mark => exact .mark _ _
  | ap _ _ l u => exact .ap (l _) (u _)
  | bind _ ih =>
    apply Edit.bind
    have d := ih (Option.map r)
    rw [renRen] at d
    rw [renRen]; exact d

theorem Edit.assign (e : Edit f m n) {s t : A → T B}
    (p : ∀ i, Edit (sub t f) (s i) (t i)) : Edit (sub t f) (sub s m) (sub t n) := by
  induction e generalizing B with
  | v => exact p _
  | mark => exact .mark _ _
  | ap _ _ l r => exact .ap (l p) (r p)
  | bind _ ih =>
    apply Edit.bind
    rw [← shift]
    apply ih
    rintro (_|x)
    · exact .v _
    rw [shift]; exact (p x).rename some

theorem Edit.subst (e : Edit f m n) (s : A → T B) :
    Edit (sub s f) (sub s m) (sub s n) := e.assign (fun _ => .refl _ _)

theorem Edit.contract {l r : T (Option A)} (e : Edit (ren some f) l r)
    (h : Edit f a b) : Edit f (sub (plug a) l) (sub (plug b) r) := by
  have g := e.assign (s := plug a) (t := plug b) (by
    rintro (_|x)
    · rw [cancel]; exact h
    exact .v _)
  rw [cancel] at g
  exact g

theorem Edit.step (e : Edit f m n) (r : Par m t) :
    ∃ u, Par n u ∧ Edit f t u := by
  induction e with
  | v => cases r; exact ⟨_,.refl _,.v _⟩
  | mark =>
    have d := (inertRigid (s := fun _ : Unit => loopZero) (fun _ => .inr rfl) ()) r
    cases d; exact ⟨_,.refl _,.mark _ _⟩
  | bind _ ih =>
    cases r with
    | lam v =>
      obtain ⟨_,p,k⟩ := ih v
      exact ⟨_,.lam p,.bind k⟩
  | ap l _ ih jh =>
    cases r with
    | app a b =>
      obtain ⟨_,p,k⟩ := ih a
      obtain ⟨_,q,h⟩ := jh b
      exact ⟨_,.app p q,.ap k h⟩
    | root a b =>
      cases l with
      | bind =>
        obtain ⟨_,p,k⟩ := ih (.lam a)
        obtain ⟨_,q,h⟩ := jh b
        cases p with
        | lam w =>
          cases k with
          | bind g => exact ⟨_,.root w q,g.contract h⟩

theorem Edit.along (e : Edit f m n) (r : Red m t) :
    ∃ u, Red n u ∧ Edit f t u := by
  induction r generalizing n with
  | refl => exact ⟨_,.refl,e⟩
  | step p _ ih =>
    obtain ⟨_,v,h⟩ := e.step p
    obtain ⟨_,j,k⟩ := ih h
    exact ⟨_,.step v j,k⟩

theorem Edit.normalEq (e : Edit f m n) (h : normal m = true) : n = m := by
  induction e with
  | v => rfl
  | mark => cases h
  | ap _ _ l r =>
    simp only [normal,Bool.and_eq_true] at h
    rw [l h.1.2,r h.2]
  | bind _ ih => rw [ih h]

theorem Edit.zero (e : Edit f loopZero m) : m = loopZero ∨ ∃ x, m = f ·ₗ x := by
  cases e with
  | mark => exact .inr ⟨_,rfl⟩
  | ap l r => left; rw [l.normalEq rfl,r.normalEq rfl]; rfl


end FrontierResearch.SlotEvaluation.Change
