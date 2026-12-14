import FrontierResearch.ZeroReturn.Sequence
import FrontierResearch.TheoryReturn.Anchors

/-! Finite certificates for the two separate tests. The same witness code
    is used for the proposed first label in both proofs. -/
namespace FrontierResearch.TheoryReturn.Search
open T Data D Histories Equations Anchors
open SuffixReturn.Rules (Pair)
open ZeroReturn.Interpolation (labels labelIff)
open RawChange.Ground (along generated)
local infixl:70 " ·ₗ " => T.app
variable {X Y A B C U V : Closed}

def verify (x y a b d : D) :=
  let v := run (l d) (p (p x y) (l (r d)))
  pick (comparison.verify (p (p (l v) a) (l (r (r d)))))
    (comparison.verify (p (p (r v) b) (r (r (r d))))) (p z z)

theorem build {x y a b d : D → D} (u : Build x) (v : Build y) (s : Build a)
    (t : Build b) (f : Build d) : Build (fun i => verify (x i) (y i) (a i) (b i) (d i)) := by
  have w := runBuild.two f.left (.pair (.pair u v) f.right.left)
  exact .casesD (comparison.build.after (.pair (.pair w.left s) f.right.right.left))
    (comparison.build.after (.pair (.pair w.right t) f.right.right.right)) (.fixed _)

theorem verifyIff : Extend X Y A B ↔
    ∃ d, verify (syntaxOf X) (syntaxOf Y) (syntaxOf A) (syntaxOf B) d = z := by
  constructor
  · intro h
    obtain ⟨t,s,u,v,e,i,j⟩ := complete h
    obtain ⟨l,a⟩ := (comparison.correct _ _).mp i
    obtain ⟨r,b⟩ := (comparison.correct _ _).mp j
    refine ⟨p t (p s (p l r)),?_⟩
    change run t (p (p (syntaxOf X) (syntaxOf Y)) s) = p (syntaxOf u) (syntaxOf v) at e
    simp only [verify,Data.l,Data.r,e,a,b]; rfl
  · rintro ⟨d,h⟩
    obtain ⟨u,v,e,j⟩ := sound X Y (l d) (l (r d))
    change run (l d) (p (p (syntaxOf X) (syntaxOf Y)) (l (r d))) = p (syntaxOf u) (syntaxOf v) at e
    unfold verify at h
    rw [e] at h
    change pick (comparison.verify (p (p (syntaxOf u) (syntaxOf A)) (l (r (r d)))))
      (comparison.verify (p (p (syntaxOf v) (syntaxOf B)) (r (r (r d))))) (p z z) = z at h
    cases t : comparison.verify (p (p (syntaxOf u) (syntaxOf A)) (l (r (r d)))) with
    | z =>
      rw [t] at h
      exact along (generated _) j ((comparison.correct _ _).mpr ⟨_,t⟩)
        ((comparison.correct _ _).mpr ⟨_,h⟩)
    | p _ _ => rw [t] at h; cases h

def Answers (C U V X : Closed) :=
  ∃ p, Extend X U (name C p) (name C diag) ∧
       Extend X V (name C p) (name C transposed)

abbrev Scalar (C X : Closed) := Answers C (name C diag) (name C transposed) X

def both (C U V X Y : Closed) :=
  Extend X U (labels C ·ₗ Y) (name C diag) ∧
  Extend X V (labels C ·ₗ Y) (name C transposed)

theorem bothIff : Answers C U V X ↔ ∃ Y, both C U V X Y := by
  constructor
  · rintro ⟨⟨a,b⟩,u,v⟩
    obtain ⟨Y,e⟩ := (labelIff C (SwapLabels.label C a b)).mp ⟨a,b,.refl⟩
    exact ⟨Y,.chain (.base e.symm) u,.chain (.base e.symm) v⟩
  · rintro ⟨Y,u,v⟩
    obtain ⟨a,b,e⟩ := (labelIff C (labels C ·ₗ Y)).mpr ⟨Y,.refl⟩
    exact ⟨(a,b),.chain (.base e.symm) u,.chain (.base e.symm) v⟩

theorem test (C U V F : Closed) : Histories.Search (fun x => Answers C U V (F ·ₗ x)) := by
  let runAt := fun (Z : Closed) (q : Pair) (x y d : D) =>
    verify (p (syntaxOf F) x) (syntaxOf Z)
      (p (syntaxOf (labels C)) (syntaxOf (Interpret.term y))) (syntaxOf (name C q)) d
  let check := fun x d => pick (runAt U diag x (l d) (l (r d)))
    (runAt V transposed x (l d) (r (r d))) (p z z)
  have go (Z : Closed) (q : Pair) (X : Closed) (i : D) :
      Extend (F ·ₗ X) Z (labels C ·ₗ Interpret.term i) (name C q) ↔
        ∃ d, runAt Z q (syntaxOf X) i d = z := verifyIff
  have k := Interpret.codeBuild.after (.left (.right .input))
  refine ⟨check,.casesD (build (.pair (.fixed _) (.left .input)) (.fixed _) (.pair (.fixed _) k)
    (.fixed _) (.left (.right (.right .input))))
    (build (.pair (.fixed _) (.left .input)) (.fixed _) (.pair (.fixed _) k)
    (.fixed _) (.right (.right (.right .input)))) (.fixed _),?_⟩
  intro x
  dsimp only
  rw [bothIff]
  constructor
  · rintro ⟨Y,u,v⟩
    obtain ⟨i,e⟩ := Interpret.covers Y
    obtain ⟨j,h⟩ := (go U diag x i).mp (.chain (.base (.app .refl e)) u)
    obtain ⟨k,b⟩ := (go V transposed x i).mp (.chain (.base (.app .refl e)) v)
    exact ⟨p i (p j k), by simp only [check,l,r,h,b]; rfl⟩
  · rintro ⟨d,h⟩
    unfold check at h
    cases j : runAt U diag (syntaxOf x) (l d) (l (r d)) with
    | z =>
      rw [j] at h
      exact ⟨_,(go U diag _ _).mpr ⟨_,j⟩,(go V transposed _ _).mpr ⟨_,h⟩⟩
    | p _ _ => rw [j] at h; cases h

end FrontierResearch.TheoryReturn.Search
