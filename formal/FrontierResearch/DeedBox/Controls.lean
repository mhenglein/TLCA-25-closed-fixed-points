import FrontierResearch.DeedBox.Escape
import FrontierResearch.FiniteIterates

namespace FrontierResearch.DeedBox
open T Factor FiniteIterates
local infixl:70 " •ₗ " => T.app

theorem observer (h z : Closed) : Beta (wrap h •ₗ pack z) (h •ₗ pack z) :=
  runWrap h _ (reset z)

theorem boxed {f z : Closed} : Fixed (D f) (pack z) ↔ Fixed f z := by
  constructor
  · intro e
    have a := (simulate f z).symm.trans e
    exact (extract _).symm.trans ((Beta.app a .refl).trans (extract _))
  · exact fun e => (simulate f z).trans (packCongr e)

theorem sameSlice (f x : Closed) :
    Fixed (later (compile f)) x ↔ Fixed (D f) x ∧ Reset x := by
  constructor
  · intro e
    have a := (packRead _ _).trans e
    exact ⟨(Beta.app .refl a.symm).trans ((boxed.mpr (readFixed e)).trans a),
      (Beta.app a.symm .refl).trans (reset _)⟩
  · rintro ⟨e,r⟩
    obtain ⟨b,a⟩ := inverse e r
    exact (Beta.app .refl a.symm).trans ((packFixed b).trans a)

theorem constant (m x : Closed) :
    Fixed (D (const m)) x ∧ Reset x ↔ Beta x (pack m) := by
  constructor
  · rintro ⟨e,r⟩
    exact e.symm.trans ((runD _ _ r).trans (packCongr (constApply _ _)))
  · intro a
    exact ⟨(Beta.app .refl a).trans ((boxed.mpr (constApply m m)).trans a.symm),
      (Beta.app a .refl).trans (reset _)⟩

theorem identity (z : Closed) : Fixed (D ident) (pack z) := boxed.mpr (identFixed _)

theorem padded (f : Closed) (i : Nat) :
    Fixed (D f) (candidate (D f) i) ∧ ¬ Reset (candidate (D f) i) :=
  ⟨fixedCandidate _ _,decodedMisses (constApply _ _) i⟩

theorem inside (f : Closed) (i : Nat) :
    Fixed (D f) (pack (candidate f i)) ∧ Reset (pack (candidate f i)) :=
  ⟨boxed.mpr (fixedCandidate _ _),reset _⟩

end FrontierResearch.DeedBox
