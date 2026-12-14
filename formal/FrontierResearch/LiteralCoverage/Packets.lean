import FrontierResearch.FiniteSections.Results
import FrontierResearch.PeriodicOpen.Bounds

/-! A surviving free argument of the guarded shape is present as the
tag of an entire recursive call. Merely finding a discarded tag would
not suffice. Record its position before inserting any payload. -/
namespace FrontierResearch.LiteralCoverage.Packets
open T Factor Bohm BohmSeed Generator Relevant FiniteSections.Tag FiniteSections.Guard
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {e : Program} {a : T A} {z : A} {m n : T Unit}

inductive Shows (e : Program) : {A : Type} → A → T A → Prop where
  | here {A : Type} {z : A} : Shows e z (packet e z)
  | left {A : Type} {z : A} {a b : T A} : Shows e z a → Shows e z (a ·ₗ b)
  | right {A : Type} {z : A} {a b : T A} : Shows e z b → Shows e z (a ·ₗ b)
  | under {A : Type} {z : A} {t : T (Option A)} :
      Shows e (some z) t → Shows e z (lam t)

theorem mapped (h : Shows e z a) (r : A → B) : Shows e (r z) (ren r a) := by
  induction h generalizing B with
  | here => rw [renAsSub]; simp only [packet,sub,wingSub]; exact .here
  | left _ ih => exact .left (ih r)
  | right _ ih => exact .right (ih r)
  | under _ ih => exact .under (ih (Option.map r))

theorem find (g : Safe e z a) : Shows e z a ∨ ∃ b, Red a b ∧ ¬ Uses z b := by
  induction g with
  | raw h => exact .inr ⟨_,.refl,fun e => h (Eq.symm e)⟩
  | sealedTag => exact .inl .here
  | dead _ ih =>
    rcases ih with s | ⟨_,r,t⟩
    · exact .inl (.left (.under (mapped s some)))
    · exact .inr ⟨_,fire.trans (by rw [cancel]; exact r),t⟩
  | ap _ _ ih jh =>
    rcases ih with s | ⟨_,p,t⟩
    · exact .inl (.left s)
    rcases jh with s | ⟨_,q,w⟩
    · exact .inl (.right s)
    · exact .inr ⟨_,.app p q,fun u => Or.elim u t w⟩
  | bind _ ih =>
    rcases ih with s | ⟨_,r,t⟩
    · exact .inl (.under s)
    · exact .inr ⟨_,.lam r,t⟩

theorem keep (g : Safe e () m) (h : Retained m) (r : Red m n) : Shows e () n := by
  rcases find (along g r) with s | ⟨_,p,t⟩
  · exact s
  obtain ⟨_,rfl⟩ := PeriodicOpen.Bounds.disappears t
  exact (h _ (r.trans p).sound).elim

def marked (e : Program) (X : Closed) : Closed := wing e X ·ₗ wing e X ·ₗ X

theorem position (h : Shows e z a) (X : Closed) {s : A → T B} (w : s z = closedIn X) :
    Part (marked e X) (sub s a) := by
  induction h generalizing B with
  | here =>
    simp only [packet,sub,wingSub,w]
    have p : Part (marked e X) (closedIn (marked e X) : T B) := .here
    simp only [closedIn,renAsSub,marked,sub,wingSub] at p ⊢
    exact p
  | left _ ih => exact .left (ih w)
  | right _ ih => exact .right (ih w)
  | under _ ih =>
    apply Part.under
    apply ih (s := up s)
    rw [up,w,closedIn,renRen]
    congr 1
    funext x
    nomatch x

theorem written (h : Shows e () m) (X : Closed) :
    Part (marked e X) (FiniteSections.Live.useAt m X) :=
  position h X (s := fun _ => X) (closedSelf X).symm

end FrontierResearch.LiteralCoverage.Packets
