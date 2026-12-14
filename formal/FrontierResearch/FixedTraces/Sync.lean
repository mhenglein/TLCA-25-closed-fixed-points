import FrontierResearch.FixedTraces.Pairing

/-! Stop at the exact pair of outputs. Every paired ordinary head step
    advances both programs. The overapplied cases can never finish unary. -/
namespace FrontierResearch.FixedTraces.Sync
open T Stages WeakHead Record Pairing
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {m n r t p q : T A} {f : A} {c d : Body} {b : Nat}

theorem stop (h : Path (var f ·ₗ m) n) : n = var f ·ₗ m := by
  cases h with
  | refl => rfl
  | step a _ => cases a with | left z => cases z

theorem noStep (a : Over f m) (h : Head m n) : False := by
  induction a generalizing n with
  | two => cases h with | left z => cases z with | left w => cases w
  | more a ih =>
    cases h with
    | root => cases a
    | left z => exact ih z

theorem noFinish (a : Over f m) (h : Path m (var f ·ₗ n)) : False := by
  generalize e : var f ·ₗ n = v at h
  cases h with
  | refl =>
    cases e
    cases a with | more p => cases p
  | step z _ => exact noStep a z

theorem move (h : Same c d b f m n) (a : Head m p) :
    Over f m ∨ Over f n ∨ ∃ q, Head n q ∧ Same c d b f p q := by
  induction h with
  | atom => cases a
  | abs => cases a
  | hit | first => cases a with | left g => cases g
  | last => cases a
  | bad k => exact k.imp_right Or.inl
  | ap l r ih _ =>
    cases a with
    | left z =>
      rcases ih z with u | v | ⟨_,w,k⟩
      · exact .inl (.more u)
      · exact .inr (.inl (.more v))
      · exact .inr (.inr ⟨_,.left w,.ap k r⟩)
    | root =>
      cases l with
      | abs t => exact .inr (.inr ⟨_,.root,t.plugged r⟩)
      | last => exact .inr (.inl .two)
      | bad g =>
        rcases g with k | k
        · cases k
        · exact .inr (.inl (.more k))

theorem finish (h : Same c d b f (var f ·ₗ m) n) (a : Path n (var f ·ₗ q)) :
    Contact c d b f m q := by
  cases h with
  | hit t =>
    cases (app.inj (stop a)).2
    exact t
  | first => cases a with | step z _ => cases z
  | ap l _ =>
    cases l with
    | atom e => exact (e rfl).elim
    | bad k =>
      rcases k with z | z
      · cases z
      · exact (noFinish (.more z) a).elim
  | bad k =>
    rcases k with z | z
    · cases z with | more v => cases v
    · exact (noFinish z a).elim

theorem sync (h : Same c d b f m n) (l : Path m (var f ·ₗ p))
    (r : Path n (var f ·ₗ q)) : Contact c d b f p q := by
  generalize e : var f ·ₗ p = u at l
  induction l generalizing n with
  | refl => cases e; exact finish h r
  | step a w ih =>
    rcases move h a with z | z | ⟨_,k,d⟩
    · exact (noStep z a).elim
    · exact (noFinish z r).elim
    cases r with
    | refl => cases k with | left g => cases g
    | step j s =>
      cases j.det k
      exact ih d s e

end FrontierResearch.FixedTraces.Sync
