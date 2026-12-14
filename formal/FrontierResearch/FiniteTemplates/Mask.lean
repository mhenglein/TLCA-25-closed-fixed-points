import FrontierResearch.FiniteTemplates.Guard

/-! Follow the three supplied arguments across substitution. A marked
    application of the guarded operator becomes an inert head. -/
namespace FrontierResearch.FiniteTemplates.Mask
open T WeakHead Bohm BohmSeed Recurrence Address Guard
open Injective (it itSub itCongr Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α δ : Type} {m n l v r : T α} {i j k : Nat} {X Y Z C R : Closed}

inductive Origin (x y z : α) : T α → Prop where
  | left : Origin x y z (var y)
  | right : Origin x y z (var z)
  | step {p : T α} : Origin x y z (var x ·ₗ p)

inductive Trace (i : Nat) : {α : Type} → α → α → α → T α → T α → Prop where
  | active {α : Type} {x y z : α} {u : T (Option α)} :
      Trace i x y z (var x) (lam (guard i ·ₗ u))
  | done {α : Type} {x y z : α} {p u : T α} :
      Origin x y z p → Trace i x y z p (guard i ·ₗ u)
  | var {α : Type} {x y z t : α} : Trace i x y z (var t) (var t)
  | app {α : Type} {x y z : α} {p q u v : T α} :
      Trace i x y z p u → Trace i x y z q v → Trace i x y z (app p q) (app u v)
  | lam {α : Type} {x y z : α} {p u : T (Option α)} :
      Trace i (some x) (some y) (some z) p u → Trace i x y z (lam p) (lam u)

variable {x y z : α} {x' y' z' : δ}

theorem rename (h : Trace i x y z m n) (g : α → δ) :
    Trace i (g x) (g y) (g z) (ren g m) (ren g n) := by
  induction h generalizing δ with
  | active => rw [ren,ren,ren,guardRen]; exact .active
  | done e =>
    rw [ren,guardRen]
    apply Trace.done
    cases e with | left => exact .left | right => exact .right | step => exact .step
  | var => exact .var
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ v => exact .lam (v (Option.map g))

theorem subst (h : Trace i x y z m n) {s t : α → T δ}
    (a : s x = var x') (b : s y = var y') (c : s z = var z')
    (g : ∀ j, Trace i x' y' z' (s j) (t j)) :
    Trace i x' y' z' (sub s m) (sub t n) := by
  induction h generalizing δ with
  | active => rw [sub,sub,sub,guardSub,a]; exact .active
  | done e =>
    rw [sub,guardSub]
    apply Trace.done
    cases e with
    | left => rw [sub,b]; exact .left
    | right => rw [sub,c]; exact .right
    | step => rw [sub,sub,a]; exact .step
  | var => exact g _
  | app _ _ l r => exact .app (l a b c g) (r a b c g)
  | lam _ v =>
    apply Trace.lam
    apply v
    · rw [up,a]; rfl
    · rw [up,b]; rfl
    · rw [up,c]; rfl
    · rintro (_|j)
      · exact .var
      · exact rename (g j) some

theorem self (i : Nat) (x y z : α) (m : T α) : Trace i x y z m m := by
  induction m with
  | var => exact .var
  | app _ _ l r => exact .app (l _ _ _) (r _ _ _)
  | lam _ u => exact .lam (u _ _ _)

theorem pull (h : Trace i x y z m n) (r : Par n v) :
    ∃ q, Par m q ∧ Trace i x y z q v := by
  induction r with
  | var => exact ⟨_,.refl _,h⟩
  | lam u ih =>
    cases h with
    | active => cases u with
      | app a _ => rw [rigid _ a]; exact ⟨_,.refl _,.active⟩
    | lam e =>
      obtain ⟨_,p,k⟩ := ih e
      exact ⟨_,.lam p,.lam k⟩
  | app a _ l r =>
    cases h with
    | done e => rw [rigid _ a]; exact ⟨_,.refl _,.done e⟩
    | app d e =>
      obtain ⟨_,p,g⟩ := l d
      obtain ⟨_,q,h⟩ := r e
      exact ⟨_,.app p q,.app g h⟩
  | root u _ l r =>
    cases h with
    | app d e =>
      cases d with
      | active =>
        cases u with
        | app a _ =>
          rw [sub,rigid _ a,guardSub]
          exact ⟨_,.refl _,.done .step⟩
      | lam w =>
        obtain ⟨_,p,g⟩ := l w
        obtain ⟨_,q,t⟩ := r e
        refine ⟨_,.root p q,subst g rfl rfl rfl ?_⟩
        rintro (_|j)
        · exact t
        · exact .var

theorem lift (h : Trace i x y z m n) (r : Red n v) :
    ∃ q, Red m q ∧ Trace i x y z q v := by
  induction r generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step u _ ih =>
    obtain ⟨_,p,t⟩ := pull h u
    obtain ⟨_,v,k⟩ := ih t
    exact ⟨_,.step p v,k⟩

theorem clean (h : Trace i x y z m n) (k : Factor.normal n = true) : m = n := by
  induction h with
  | active | done => cases k
  | var => rfl
  | lam _ ih => exact congrArg _ (ih k)
  | app _ _ l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
    rw [l (Bool.and_eq_true_iff.mp u).2,r v]

theorem whole (h : Trace i x y z m (guard i)) : m = guard i := by
  cases h with
  | app l r =>
    cases l with
    | app u v =>
      rw [clean u (tagNormal _),clean v (tagNormal _),clean r (tagNormal _)]
      rfl

theorem origin (h : Trace i x y z m (guard i ·ₗ v)) :
    Origin x y z m ∨ ∃ u, m = guard i ·ₗ u := by
  cases h with
  | done e => exact .inl e
  | app l _ => exact .inr ⟨_,by rw [whole l]⟩

variable {p : Guard.Body} {u : Stages.Body}

theorem project (s : Safe i p)
    (h : Red (sub (args (lam (guard i ·ₗ u)) (guard i ·ₗ X) (guard i ·ₗ Y)) p)
      (guard i ·ₗ R)) :
    Path p a ∨ ∃ q, Path p (f ·ₗ q) ∧ Safe i q := by
  let g := args (lam (guard i ·ₗ u)) (guard i ·ₗ X) (guard i ·ₗ Y)
  have w := subst (self i .op .first .second p) (s := var)
    (t := fun x => ren (Empty.elim : Empty → Name) (g x)) rfl rfl rfl (by
      intro j
      cases j with
      | op => simp only [g,args,ren,guardRen]; exact .active
      | first => simp only [g,args,ren,guardRen]; exact .done .left
      | second => simp only [g,args,ren,guardRen]; exact .done .right)
  rw [subId,← renSub] at w
  obtain ⟨_,r,d⟩ := lift w (h.map (f := ren (Empty.elim : Empty → Name))
    (fun l => l.rename _))
  rw [ren,guardRen] at d
  rcases origin d with o | ⟨q,rfl⟩
  · cases o with
    | left =>
      obtain ⟨_,k,j⟩ := factor r
      cases j
      exact .inl k
    | right => exact (s.1 ⟨0,r.sound⟩).elim
    | step =>
      obtain ⟨_,k,j⟩ := factor r
      cases j with
      | app t _ =>
        cases t
        exact .inr ⟨_,k,tail (safeBeta s k.red.sound)⟩
  · exact (s.2 ⟨0,q,r.sound⟩).elim

end FrontierResearch.FiniteTemplates.Mask
