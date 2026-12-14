import FrontierResearch.FiniteSections.Codes

/-! The chosen writing matters. Quantify over an actual Iota tree inside
the search. Only its value is transported across beta equality. -/
namespace FrontierResearch.FiniteSections.Batch
open T Data D Histories RepresentedActions FiniteInterpolation Trial Codes
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open TestPair (Find first second)
open OneContext.Local (Hit)
abbrev Task := D → Closed → Prop

def Finds (P : Task) := ∃ f : D → D → D, Build (pack2 f) ∧
  ∀ d y, P d y ↔ ∃ t, f (p d (syntaxOf y)) t = z

variable {P R : Task}

theorem both (a : Finds P) (b : Finds R) : Finds fun d y => P d y ∧ R d y := by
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
    cases t : f (p x (syntaxOf y)) (l d) with
    | z => unfold check at e; rw [t] at e; exact ⟨⟨_,t⟩,⟨_,e⟩⟩
    | p _ _ => unfold check at e; rw [t] at e; cases e

theorem every {α : Type _} {T : α → Task} (l : List α) (b : ∀ i, Finds (T i)) :
    Finds (fun d y => ∀ i ∈ l, T i d y) := by
  induction l with
  | nil => exact ⟨fun _ _ => z,.fixed _,fun d y => by simp; exact ⟨z,trivial⟩⟩
  | cons i l ih =>
    simp only [List.forall_mem_cons]
    exact both (b i) ih

theorem bind (a : Finds P) :
    Find (fun x y => ∃ d, Beta (Interpret.term d) x ∧ P d y) := by
  obtain ⟨f,k,u⟩ := a
  let g := fun x d => comparison.verify (p (p (syntaxOf (Interpret.term (l d))) (l x))
    (l (r d)))
  let v := fun x d => f (p (l d) (r x)) (r (r d))
  let check := fun x d => pick (g x d) (v x d) (p z z)
  have bg : Build (pack2 g) := comparison.build.after
    (.pair (.pair (Interpret.codeBuild.after (.left (.right .input))) (.left (.left .input)))
      (.left (.right (.right .input))))
  have bv : Build (pack2 v) := k.two (.pair (.left (.right .input)) (.right (.left .input)))
    (.right (.right (.right .input)))
  refine ⟨check,.casesD bg bv (.fixed _),?_⟩
  intro x y
  constructor
  · rintro ⟨d,e,h⟩
    obtain ⟨i,c⟩ := (comparison.correct _ _).mp e
    obtain ⟨j,b⟩ := (u _ _).mp h
    exact ⟨p d (p i j),by simp only [check,g,v,l,r,c,pick,b]⟩
  · rintro ⟨d,e⟩
    unfold check at e
    cases t : g (p (syntaxOf x) (syntaxOf y)) d with
    | z =>
      rw [t] at e
      exact ⟨_,(comparison.correct _ _).mpr ⟨_,t⟩,(u _ _).mpr ⟨_,e⟩⟩
    | p _ _ => rw [t] at e; cases e

theorem testPoint (C : Closed) (i : Closed) : Finds (fun d y => Good C y (ask i d)) := by
  obtain ⟨f,h,u⟩ := good C first second
  refine ⟨fun x t => f (p (r x) (syntaxOf (ask i (l x)))) t,
    h.two (.pair (.right (.left .input)) ((askBuild i).after (.left (.left .input))))
      (.right .input),fun d y => u y (ask i d)⟩

theorem given (C x : Closed) : Finds (fun _ y => Hit C y x) := by
  obtain ⟨f,h,u⟩ := hit C first second
  exact ⟨fun d t => f (p (r d) (syntaxOf x)) t,
    h.two (.pair (.right (.left .input)) (.fixed _)) (.right .input),fun _ y => u y x⟩

def Meets (C : Closed) (l : List Closed) (s : List Closed) (d : D) (y : Closed) :=
  (∀ x ∈ l, Hit C y x) ∧ ∀ i ∈ s, Good C y (ask i d)

theorem choose (c : FiniteTests C) (l : List Closed) (s : List Closed) :
    ∃ d, Meets C l s d (Interpret.term d) := by
  have b : Finds (Meets C l s) :=
    both (every (T := fun x _ y => Hit C y x) l (given _))
      (every (T := fun i d y => Good C y (ask i d)) s (testPoint _))
  have lift (x y z : Closed) (e : Beta y z)
      (t : ∃ d, Beta (Interpret.term d) x ∧ Meets C l s d y) :
      ∃ d, Beta (Interpret.term d) x ∧ Meets C l s d z := by
    obtain ⟨d,h,u,m⟩ := t
    exact ⟨d,h,fun x v => TwoZeros.transport e (u x v),fun i w => transport e .refl (m i w)⟩
  have ok (x : Closed) : ∃ y d, Beta (Interpret.term d) x ∧ Meets C l s d y := by
    obtain ⟨d,h⟩ := Interpret.covers x
    let t := l ++ s.map (fun i => ask i d)
    obtain ⟨y,m⟩ := simultaneous c (t.map const)
    have a (w : Closed) (v : w ∈ t) : Good C y w :=
      transport .refl (constApply _ _) (m (const w) (List.mem_map_of_mem v))
    exact ⟨y,d,h,fun w v => (a w (List.mem_append_left _ v)).1,
      fun i v => a _ (List.mem_append_right _ (List.mem_map_of_mem v))⟩
  obtain ⟨x,y,e,d,h,u,m⟩ := coincide (bind b) lift ok
  have w := (h.trans e).symm
  exact ⟨d,fun x v => TwoZeros.transport w (u x v),fun i v => transport w .refl (m i v)⟩

end FrontierResearch.FiniteSections.Batch
