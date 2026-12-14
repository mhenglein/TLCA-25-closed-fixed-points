import FrontierResearch.SlotEvaluation.Replace

/-! Read the edited term using only a whole slot in either orientation.
The parameter may be open. The enclosing term can have other free variables. -/
namespace FrontierResearch.SlotEvaluation.Hide
open T Factor BohmSeed Bohm Recurrence Probes Slots Replace
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {B : Type} {a b c d m n t f g : T A}

theorem congr (e : Link f g m n) {s t : A → T B}
    (u : sub s f = sub t f) (v : sub s g = sub t g) (j : sub s m = sub t m) :
    sub s n = sub t n := by
  induction e generalizing B with
  | v => exact j
  | tag | flipped => rw [encSub,encSub,u,v]
  | ap _ _ l r =>
    obtain ⟨h,k⟩ := T.app.inj j
    rw [sub,sub,l u v h,r u v k]
  | bind _ ih =>
    rw [sub,sub]
    apply congrArg T.lam
    exact ih (by rw [shift,shift,u]) (by rw [shift,shift,v]) (T.lam.inj j)

theorem peel {u : T (Option A)} (v : Link (ren some f) (ren some g) (ren some m) u) :
    ∃ a, u = ren some a ∧ Link f g m a := by
  let s := plug (closedIn ident : T A)
  have h := v.assign (s := s) (t := s) (fun _ => .refl _ _ _)
  simp only [s,cancel] at h
  refine ⟨sub s u,?_,h⟩
  have i (x : T A) :
      sub var (ren some x) = sub (fun j => ren some (s j)) (ren some x) := by
    rw [subId,← renSub]; unfold s; rw [cancel]
  have q := congr v (i f) (i g) (i m)
  rw [subId,← renSub] at q
  exact q

theorem build (e : Link f g m n) (s : A → T B) (x : T B) :
    ∃ w : T B, ∀ {D : Type} (u : B → T D) (v : A → T D),
      sub u x = enc (sub v f) (sub v g) → sub u (sub s m) = sub v m →
      Beta (sub u w) (sub v n) := by
  induction e generalizing B with
  | v j =>
    refine ⟨s j,?_⟩
    intro D u v _ h
    rw [sub] at h
    rw [h]; exact .refl
  | tag =>
    refine ⟨x,?_⟩
    intro D u v h _
    rw [encSub,h]; exact .refl
  | flipped =>
    refine ⟨wrap x,?_⟩
    intro D u v h _
    rw [wrapSub,h,encSub]
    exact (unroll _ _).sound.symm
  | ap _ _ l r =>
    obtain ⟨a,j⟩ := l s x
    obtain ⟨b,k⟩ := r s x
    refine ⟨a ·ₗ b,?_⟩
    intro D u v h p
    obtain ⟨d,e⟩ := T.app.inj p
    exact .app (j u v h d) (k u v h e)
  | bind _ ih =>
    obtain ⟨w,p⟩ := ih (up s) (ren some x)
    refine ⟨lam w,?_⟩
    intro D u v h d
    apply Beta.lam
    apply p (up u) (up v)
    · rw [shift,shift,shift,h]; rfl
    exact T.lam.inj d

theorem mask (e : Link f g (closedIn X) n) :
    ∃ U : Closed, Beta (closedIn U ·ₗ enc f g) n := by
  obtain ⟨w,h⟩ := build e (fun _ => (closedIn ident : T (Option Empty))) (var none)
  refine ⟨lam w,?_⟩
  apply (OpenFixedEquations.Section.abs _ _).trans
  have d := h (fun _ => enc f g) var (by rw [subId,subId]; rfl)
    (by simp only [closedSub])
  rw [subId] at d
  exact d


end FrontierResearch.SlotEvaluation.Hide
