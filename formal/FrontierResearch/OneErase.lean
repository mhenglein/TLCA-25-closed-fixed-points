import FrontierResearch.AllPoints
import FrontierResearch.Relevant

/-! Count unused binders on the very same normal form that preserves all
    attainable numbers of fixed classes and satisfies the C007 restrictions. -/
namespace FrontierResearch.OneErase
open T Factor AllPoints Relevant
local infixl:70 " ·ₗ " => T.app
variable {A : Type} [inst : DecidableEq A]

def used {A : Type} [DecidableEq A] (x : A) : T A → Bool
  | var y => decide (x = y)
  | app l r => used x l || used x r
  | lam b => used (some x) b

/-- Count binders in the given finite syntax, before any application. -/
def unused : {A : Type} → [DecidableEq A] → T A → Nat
  | _, _, var _ => 0
  | _, _, app l r => unused l + unused r
  | _, _, lam b => unused b + (if used none b then 0 else 1)

theorem usedIff (x : A) (t : T A) : used x t = true ↔ Uses x t := by
  revert inst
  induction t with
  | var => intro; simp [used, Uses]
  | app _ _ l r => intro; simp [used, Uses, l, r]
  | lam _ ih => intro; exact ih (some x)

theorem zeroIff (t : T A) : unused t = 0 ↔ LambdaI t := by
  revert inst
  induction t with
  | var => intro; simp [unused, LambdaI]
  | app _ _ l r => intro; simp [unused, LambdaI, Nat.add_eq_zero_iff, l, r]
  | lam b ih =>
    intro
    rw [unused, LambdaI, Nat.add_eq_zero_iff, ih, ← usedIff]
    cases used none b
    · exact ⟨fun h => (by cases h.2), fun h => (by cases h.1)⟩
    · exact ⟨fun h => ⟨rfl,h.1⟩, fun h => ⟨h.2,rfl⟩⟩

theorem foldZero (a s k i : A) (e : Program) :
    unused (fold (var a) (var s) (var k) (var i) e) = 0 := by
  induction e with
  | leaf x => nomatch x
  | node _ _ l r => simp only [fold, unused, l, r, Nat.zero_add]
  | _ => rfl

/-- The left part of the two brackets already contains nodes and S, K, I.
    Both other branches may be arbitrary. -/
def outer (u v : T (Option (Option Empty))) : Closed :=
  lam (lam (var none ·ₗ u ·ₗ v))

theorem allFour (u v : T (Option (Option Empty))) :
    unused (dataTerm (compile (outer u v)) : T A) = 0 := by
  simp only [dataTerm, unused, foldZero]
  rfl

theorem one (F : Closed) : unused (encoded F) = 1 := by
  unfold encoded transform
  change unused (later (compile (outer _ _))) = 1
  simp only [later, unused, allFour]
  rfl

/-- Every attainable count already occurs with one unused binder. -/
theorem representation (F : Closed) :
    unused (encoded F) = 1 ∧ normal (encoded F) = true ∧
    Typed Empty.elim (encoded F) laterTy ∧ Restricted (encoded F) ∧
    Nonempty (Iso (Classes F) (Classes (encoded F))) :=
  ⟨one F, AllPoints.representation F⟩

theorem restrictedIff : Dichotomy ↔
    ∀ G : Closed, unused G = 1 → normal G = true → Typed Empty.elim G laterTy →
      Restricted G → Unique G ∨ Infinite G := by
  constructor
  · exact fun h G _ _ _ _ => h G
  · intro h F
    obtain ⟨a,b,c,d,_⟩ := representation F
    exact dichotomyBack (h _ a b c d)

theorem zeroInfinite {F G : Closed} (e : Beta F G) (h : unused G = 0) : Infinite F :=
  infiniteOfLambdaI e ((zeroIff _).mp h)

theorem zeroExample : unused ident = 0 := rfl
theorem oneExample : unused (const ident) = 1 ∧ Unique (const ident) :=
  ⟨rfl, singleton _⟩
theorem twoExample : unused (const (const ident)) = 2 := rfl
theorem missingLetters : unused (later .i) = 4 := rfl

end FrontierResearch.OneErase
