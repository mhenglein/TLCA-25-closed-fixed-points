import FrontierResearch.FixedDescent.Saturation

/-! The precise C019 states are canonical, unlike an arbitrary family
    obtained by changing the equation first. -/
namespace FrontierResearch.FixedDescent.Descent
open T Factor BohmSeed Bohm Shorten Choices
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {i j : Nat}

def arm (f : T A) := lam (lam (ren some (ren some f) ·ₗ Head.core A))
def diag (f t : T A) := arm f ·ₗ arm f ·ₗ t
def choose (i : Nat) := lam (diag fresh (ren some (witness i)))

theorem unroll (f t : T A) : Beta (diag f t) (f ·ₗ diag f t) := by
  unfold diag
  apply (Beta.app (Beta.root (m := lam (ren some (ren some f) ·ₗ Head.core A))) .refl).trans
  rw [sub,sub,BohmSeed.shift,cancel]
  apply Beta.trans Beta.root
  simp only [Head.core,Head.fork,sub,up,plug,cancel]
  exact .refl

theorem diagSub (f t : T A) (s : A → T B) :
    sub s (diag f t) = diag (sub s f) (sub s t) := by
  simp only [diag,arm,sub,BohmSeed.shift,Head.core,Head.fork,up]
  rfl

theorem chooseFpc (i : Nat) : Fpc (choose i) := by
  have p : Beta (call (choose i)) (diag fresh (ren some (witness i))) := by
    apply Beta.trans Beta.root
    change Beta (sub (plug fresh) (ren (Option.map some) (diag fresh (ren some (witness i))))) _
    rw [subRen]
    have eq : (fun x : Option Empty => plug fresh (Option.map some x)) = var := by
      funext x
      cases x with
      | none => rfl
      | some x => nomatch x
    rw [eq,subId]
    exact .refl
  exact p.trans ((unroll _ _).trans (.app .refl p.symm))

theorem armAt (b : Template) : Beta (arm (fn b)) (Head.loop (lam b)) := by
  apply Beta.lam
  apply Beta.lam
  apply Beta.trans Beta.root
  change Beta (sub (plug (Head.core Empty))
    (ren (Option.map some) (ren (Option.map some) (lam b)))) _
  rw [renRen,subRen]
  have q : (fun x : Option Empty =>
      plug (Head.core Empty) (Option.map some (Option.map some x))) = Head.insert := by
    funext x
    cases x with
    | none => rfl
    | some x => nomatch x
  rw [q]
  exact .refl

theorem specialize (b : Template) (i : Nat) :
    Beta (choose i ·ₗ fn b) (state b i) := by
  apply Beta.trans Beta.root
  rw [diagSub,cancel]
  exact .app (.app (armAt b) (armAt b)) .refl

/-- There is an actual common output endpoint from which the required
    strict decrease is impossible, for each pair of distinct tags. -/
theorem fails {b : Template} (h : ∀ Y, Fpc Y → Beta (Y ·ₗ fn b) (choose 0 ·ₗ fn b))
    (ne : i ≠ j) :
    ∃ R, Red (out b (state b i)) R ∧ Red (out b (state b j)) R ∧
      ¬ Smaller (state b i) (state b j) R := by
  have eq := (specialize b i).symm.trans
    (((h _ (chooseFpc i)).trans (h _ (chooseFpc j)).symm).trans (specialize b j))
  obtain ⟨R,u,v⟩ := churchRosser.mp eq
  apply Classical.byContradiction
  intro no
  apply Shorten.separate ne _ u v
  exact fun Q l r => Classical.byContradiction fun a => no ⟨Q,l,r,a⟩

theorem together (m : Choices.Menu) (ne : i ≠ j) :
    ∃ b : Template, fn b = Canonical.outer (Canonical.data m) ∧
      (∀ X, Fixed (fn b) X → Generator.Universal X ∧ ¬ Recurrence.Recurrent X) ∧
      (∃ X Y, Fixed (fn b) X ∧ Fixed (fn b) Y ∧ ¬ Beta X Y) ∧
      ∃ R, Red (out b (state b i)) R ∧ Red (out b (state b j)) R ∧
        ¬ Smaller (state b i) (state b j) R := by
  obtain ⟨b,e⟩ : ∃ b : Template, fn b = Canonical.outer (Canonical.data m) := ⟨_,rfl⟩
  refine ⟨b,e,?_,?_,fails ?_ ne⟩
  · rw [e]
    exact fun _ h => Saturation.allFixed h
  · rw [e]
    exact ⟨_,_,Canonical.escapeFixed _ 0,Canonical.escapeFixed _ 1,
      fun d => Nat.zero_ne_one (Canonical.distinct m _ _ d)⟩
  · rw [e]
    exact fun _ h => (Canonical.same m h).trans (Canonical.same m (chooseFpc 0)).symm

end FrontierResearch.FixedDescent.Descent
