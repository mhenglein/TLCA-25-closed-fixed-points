# Counting the wrapper without an affine restriction · Lean input

28 December 2026 · [Reproduction](row-replay.md)

Add the Payload import, [Own](Own.md) and this source, in that order. Checks the equality of the restricted sets and the two infinite counts in [the argument](triple.md).

SHA-256 `509c4bb3acef2f156cb59b63aa16d718265367ee3307ba4cd82a166faf2136dc`

```lean
namespace FrontierResearch.OwnBuild
open T Factor Injective Recurrence
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y a b c u v z r : Closed}

def guard (u : Closed) := const (const (const u))

theorem cross (u v x y : Closed) :
    Beta (triple u x ·ₗ triple v y) u := by
  apply (tripleApply _ _ _).trans
  apply (Beta.app (tripleApply _ _ _) .refl).trans
  apply (Beta.app (Beta.app (constApply (const (const u)) _) .refl) .refl).trans
  apply (Beta.app (constApply (const u) _) .refl).trans
  exact constApply u _

def shape (c : Closed) : Shorten.Template :=
  var none ·ₗ ren some (ren some (guard c)) ·ₗ var (some none)

theorem direct (c x : Closed) : Shorten.out (shape c) x = triple c x := by
  unfold Shorten.out shape triple
  simp only [sub,BohmSeed.shift,cancel]
  rfl

theorem shrink (l : Red (triple u x) r) (s : Red (triple v y) r) :
    Shorten.Smaller x y r := by
  obtain ⟨_,rfl,i⟩ := Shorten.binder l
  obtain ⟨_,w,j⟩ := Shorten.binder s
  cases T.lam.inj w
  obtain ⟨_,_,rfl,_,p⟩ := Payload.aRed i
  obtain ⟨_,_,eq,_,q⟩ := Payload.aRed j
  cases (T.app.inj eq).2
  obtain ⟨_,m,rfl⟩ := unrename x p
  obtain ⟨_,n,n'⟩ := unrename y q
  have l' := congrArg (sub (plug ident)) n'
  rw [cancel,cancel] at l'
  cases l'
  exact ⟨_,m,n,by simp only [nodes,nodesRen]; omega⟩

theorem many (c : Closed) : Infinite (Shorten.fn (shape c)) := by
  apply Shorten.infinite .refl
  intro x y _ _ r l s
  rw [direct] at l s
  exact shrink l s

def diagonal (F x : Closed) := triple (F ·ₗ (x ·ₗ x)) x
def row (F a x : Closed) := triple (F ·ₗ (a ·ₗ x)) x

theorem congr (y : Closed) (r : Beta v u) : Beta (triple v y) (triple u y) := by
  have k {p q : Closed} (e : Beta p q) : Beta (const p) (const q) :=
    Beta.lam (weaken e some)
  exact Injective.boxCongr (k (k (k r))) .refl

theorem rowLaw (hx : Beta (diagonal F a) a) :
    Beta (row F a y) y ↔ Beta (triple (a ·ₗ a) y) y := by
  have t : Beta (F ·ₗ (a ·ₗ a)) (a ·ₗ a) :=
    (tripleSelf _ _).symm.trans (Beta.app hx hx)
  have h {w : Closed} (s : Beta (triple w y) y) : Beta (a ·ₗ y) (a ·ₗ a) :=
    (Beta.app hx.symm s.symm).trans ((cross _ _ _ _).trans t)
  constructor
  · intro l
    exact (congr y ((Beta.app .refl (h l)).trans t)).symm.trans l
  · intro l
    exact (congr y ((Beta.app .refl (h l)).trans t)).trans l

theorem below (fc : Fixed F c) (u : Beta (triple c y) y) : Beta (diagonal F y) y := by
  have e : Beta (y ·ₗ y) c :=
    (Beta.app u.symm u.symm).trans (cross _ _ _ _)
  exact (congr y ((Beta.app .refl e).trans fc)).trans u

theorem forward (u : Fixed (Shorten.fn (shape c)) x) : Beta (triple c x) x := by
  have d : Beta (Shorten.fn (shape c) ·ₗ x) (Shorten.out (shape c) x) := .root
  rw [direct] at d
  exact d.symm.trans u

theorem wrapper (F : Closed) :
    (∃ h : Nat → Closed, (∀ i, Beta (diagonal F (h i)) (h i)) ∧
        ∀ i j, Beta (h i) (h j) → i = j) ∧
    (∀ a, Beta (diagonal F a) a →
      ∃ g : Nat → Closed, (∀ i, Beta (row F a (g i)) (g i)) ∧
        ∀ i j, Beta (g i) (g j) → i = j) := by
  constructor
  · obtain ⟨h,f,s⟩ := many (point F)
    exact ⟨h,fun i => below (pointFixed _) (forward (f i)),s⟩
  · intro a e
    obtain ⟨g,f,s⟩ := many (a ·ₗ a)
    exact ⟨g,fun i => (rowLaw e).mpr (forward (f i)),s⟩

#print axioms cross
#print axioms rowLaw
#print axioms wrapper
end FrontierResearch.OwnBuild
```
