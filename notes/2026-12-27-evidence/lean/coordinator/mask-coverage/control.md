# control.lean

Historical Lean input for coordinator/mask-coverage. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Projection
namespace FrontierResearch.MaskCoverage
open T Injective
local infixl:70 " ·ₗ " => T.app
def pi : Closed := lam (lam (var (some none)))
def sg : Closed := lam (lam (var none))
def D : Closed := lam (lam
  (var (some none) ·ₗ var none ·ₗ const
    (var none ·ₗ ren some (ren some sg) ·ₗ
      (var none ·ₗ ren some (ren some pi) ·ₗ var none))))
def C := D ·ₗ sg ·ₗ D
theorem back : Beta (D ·ₗ pi ·ₗ D) D := by
  exact (.trans (.app .root .refl) (.trans .root (.trans (.app .root .refl) .root)))
theorem emit : Beta C (const C) := by
  have a : Beta C (const (D ·ₗ sg ·ₗ (D ·ₗ pi ·ₗ D))) :=
    .trans (.app .root .refl) (.trans .root (.trans (.app .root .refl) .root))
  exact a.trans (.lam (Factor.weaken (.app (.refl (m := D ·ₗ sg)) back) some))
theorem off (K : Closed) : ¬Beta (box C ident) K ∨ ¬Beta (box C pi) K := by
  by_cases h : Beta (box C ident) K
  · right
    intro k
    have d := (project (h.trans k.symm)).2
    have i : Rigid ident := by intro n t; cases t with | lam p => cases p; rfl
    have j : Rigid pi := by
      intro n t
      cases t with | lam p => cases p with | lam q => cases q; rfl
    cases rigidBeta i j d
  · exact .inl h
def S (a : Closed) := lam (var none ·ₗ ren some a)
-- Speed one. H is the closed binary row abstraction.
def R (H J : Closed) : Closed :=
  let v := (var none : T (Option (Option Empty))) ·ₗ lam (var none)
  lam (lam (ren some (ren some H) ·ₗ box v (ren some (ren some J)) ·ₗ
    (var (some none) ·ₗ var (some none) ·ₗ lam (var none ·ₗ ren some (const v)))))
def X (H J : Closed) := R H J ·ₗ R H J ·ₗ S C
theorem opens (H J : Closed) :
    Beta (X H J) (H ·ₗ box (S C ·ₗ ident) J ·ₗ
      (R H J ·ₗ R H J ·ₗ S (const (S C ·ₗ ident)))) := by
  unfold X
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,subBox,up,plug,cancel,BohmSeed.shift,const]
  exact .refl
theorem actual (H J : Closed) : Fixed (H ·ₗ box C J) (X H J) := by
  have k : Beta (S C ·ₗ ident) C := .trans .root .root
  have t : Beta (const (S C ·ₗ ident)) C := (Beta.lam (Factor.weaken k some)).trans emit.symm
  have p : Beta (S (const (S C ·ₗ ident))) (S C) := .lam (.app .refl (Factor.weaken t some))
  exact ((opens H J).trans (.app (.app .refl (boxCongr k .refl)) (.app .refl p))).symm
-- Common endpoint addresses. Zero chooses a key and positive numbers
-- choose distinct old child sites in that list, indexed afresh at this endpoint.
def route (l : List Nat) := l.map Nat.succ
theorem outside (a b k tail : List Nat) (len : b.length = a.length + 1) :
    route a ++ (0 :: k) ≠ route b ++ tail := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp at len
    | cons => simp [route]
  | cons i l ih =>
    cases b with
    | nil => simp at len
    | cons j r =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      intro h
      exact ih r len (List.cons.inj h).2
#print axioms actual
#print axioms off
#print axioms outside
end FrontierResearch.MaskCoverage

```
