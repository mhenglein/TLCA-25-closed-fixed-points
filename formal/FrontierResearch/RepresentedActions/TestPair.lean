import FrontierResearch.Equations
import FrontierResearch.ZeroReturn.Interpolation

/-! Finite searches in two syntax variables. The first one may be
    asked to agree with the second on a successful search. -/
namespace FrontierResearch.RepresentedActions.TestPair
open T Histories DeedBox.Missed Data D
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
abbrev Expr := Closed → Closed → Closed
abbrev Check := Closed → Closed → Prop

variable {f g : Expr} {A B : Check} {S : Closed → Prop}

def Code (f : Expr) :=
  ∃ h : D → D, Build h ∧ ∀ x y, h (p (syntaxOf x) (syntaxOf y)) = syntaxOf (f x y)

def Find (A : Check) :=
  ∃ h : D → D → D, Build (pack2 h) ∧ ∀ x y, A x y ↔ ∃ s, h (p (syntaxOf x) (syntaxOf y)) s = z

theorem first : Code fun x _ => x := ⟨l,.left .input,fun _ _ => rfl⟩
theorem second : Code fun _ y => y := ⟨r,.right .input,fun _ _ => rfl⟩
theorem lit (t : Closed) : Code fun _ _ => t := ⟨_,.fixed _,fun _ _ => rfl⟩

theorem app (a : Code f) (b : Code g) : Code fun x y => f x y ·ₗ g x y := by
  obtain ⟨_,h,u⟩ := a
  obtain ⟨_,k,v⟩ := b
  refine ⟨_,.pair h k,?_⟩
  intro x y
  dsimp only
  rw [u,v]
  rfl

theorem run (s : Search S) (a : Code f) : Find fun x y => S (f x y) := by
  obtain ⟨h,k,u⟩ := a
  obtain ⟨t,g,v⟩ := s
  refine ⟨fun x d => t (h x) d,g.two (k.after (.left .input)) (.right .input),?_⟩
  intro x y
  dsimp only
  rw [u,v]

theorem eq (a : Code f) (b : Code g) : Find fun x y => Beta (f x y) (g x y) := by
  obtain ⟨h,k,u⟩ := a
  obtain ⟨h',k',u'⟩ := b
  refine ⟨fun x d => comparison.verify (p (p (h x) (h' x)) d),
    comparison.build.after (.pair (.pair (k.after (.left .input)) (k'.after (.left .input)))
      (.right .input)),?_⟩
  intro x y
  dsimp only
  rw [u,u']
  exact comparison.correct _ _

theorem both (a : Find A) (b : Find B) : Find fun x y => A x y ∧ B x y := by
  obtain ⟨f,h,u⟩ := a
  obtain ⟨g,k,v⟩ := b
  let check := fun x d => pick (f x (l d)) (g x (r d)) (p z z)
  refine ⟨check,.casesD (h.two (.left .input) (.left (.right .input)))
    (k.two (.left .input) (.right (.right .input))) (.fixed _),?_⟩
  intro x y
  dsimp only
  rw [u,v]
  constructor
  · rintro ⟨⟨i,e⟩,⟨j,t⟩⟩
    exact ⟨p i j,by simp only [check,l,r,e,t]; rfl⟩
  · rintro ⟨d,e⟩
    cases t : f (p (syntaxOf x) (syntaxOf y)) (l d) with
    | z => unfold check at e; rw [t] at e; exact ⟨⟨_,t⟩,⟨_,e⟩⟩
    | p _ _ => unfold check at e; rw [t] at e; cases e

theorem each {ι : Type 1} (l : List ι) {C : ι → Check} (k : ∀ i, Find (C i)) :
    Find fun x y => ∀ i ∈ l, C i x y := by
  induction l with
  | nil => exact ⟨fun _ _ => z,.fixed _,fun _ _ => by simp; exact ⟨z,trivial⟩⟩
  | cons i l ih =>
    simp only [List.forall_mem_cons]
    exact both (k i) ih

theorem existsRight (a : Find A)
    (k : ∀ x y y', Beta y y' → A x y → A x y') : Search fun x => ∃ y, A x y := by
  obtain ⟨f,h,u⟩ := a
  refine ⟨fun x d => f (p x (syntaxOf (Interpret.term (l d)))) (r d),
    h.two (.pair (.left .input) (Interpret.codeBuild.after (.left (.right .input))))
      (.right (.right .input)),?_⟩
  intro x
  constructor
  · rintro ⟨y,v⟩
    obtain ⟨d,e⟩ := Interpret.covers y
    obtain ⟨i,b⟩ := (u _ _).mp (k x _ _ e.symm v)
    exact ⟨p d i,b⟩
  · rintro ⟨d,b⟩
    exact ⟨Interpret.term (l d),(u _ _).mpr ⟨_,b⟩⟩

theorem avoid (a : Find A) (d : ∀ x y, Beta x y → ¬A x y)
    (k : ∀ x y y', Beta y y' → A x y → A x y') : ∃ x, ∀ y, ¬ A x y := by
  obtain ⟨f,h,u⟩ := a
  obtain ⟨s,b⟩ := Flexible.steps h
  have miss (i : Nat) (m : Beta (s 0) (s i)) :
      let w := listing.decode (listing.word i)
      f (syntaxOf (s 0 ·ₗ Interpret.term (l w))) (r w) ≠ z :=
    fun e => d _ _ (m.trans ((b i).1 e)) ((u _ _).mpr ⟨_,e⟩)
  have stable (i : Nat) : Beta (s 0) (s i) := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact ih.trans ((b i).2 (miss i ih))
  refine ⟨s 0,?_⟩
  intro y v
  obtain ⟨t,e⟩ := Interpret.covers y
  obtain ⟨j,g⟩ := (u _ _).mp (k _ _ _ e.symm v)
  obtain ⟨i,w⟩ := listing.covers (p t j)
  have n := miss i (stable i)
  simp only [w,l,r] at n
  exact n g

end FrontierResearch.RepresentedActions.TestPair
