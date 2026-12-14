import FrontierResearch.GuardChain

namespace FrontierResearch.DefaultAction.Protection
open T Slots Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open Equations EquationStreams
open CycleInputs (datum raw)
variable {C a b p x y Z : Closed}

def Probe (C a p : Closed) :=
  InRange C p ∧ ¬ Beta a p ∧
  ∀ b, InRange C b → Fixed L b → Extend a p a b → Beta a b

theorem probe (e : Realizes 1 C) (i : Fin 2) : ∃ p, Probe C (pointAt C i) p := by
  obtain ⟨z,h⟩ := CycleInputs.guard e
  let v := datum C z 0
  obtain ⟨d,r⟩ := CycleInputs.dataCycle e (by decide) h 0
  have u : Fixed L (pointAt C i) := fixedControl _
  refine ⟨v,d,fun w => r ((Beta.app .refl w.symm).trans (u.trans w)),?_⟩
  intro b m f j
  obtain ⟨k,bk⟩ := (restrictedIff e b).mp ⟨m,f⟩
  by_cases t : i = k
  · subst k; exact bk.symm
  obtain ⟨l,q⟩ := (CycleInputs.settings e z 0 i).2
  have w := q _ (prefixEq z z (fun _ => raw l) (Nat.lt_succ_self 0))
  exact (h i k t _ (.chain (least (generated _)
    (by rintro _ _ ⟨rfl,rfl⟩; exact .flip w) j) (.base bk))).elim

/-- Same congruence generated from the fixed datum a. -/
def Active (C a p x : Closed) :=
  InRange C x ∧ Extend a p a x ∧ Extend a x a p

theorem proper (d : Probe C a p) (k : Active C a p x) : ¬ Fixed L x :=
  fun f => d.2.1 (collapse (d.2.2 x k.1 f k.2.1) k.2.2)

theorem itself (d : Probe C a p) : Active C a p p :=
  ⟨d.1,.add ⟨rfl,rfl⟩,.add ⟨rfl,rfl⟩⟩

theorem exchangeRight (e : Beta x y) (k : Active C a p x) : Active C a p y :=
  ⟨k.1.transport e.symm,.chain k.2.1 (.base e),
    least (generated _) (by rintro _ _ ⟨rfl,rfl⟩; exact .chain (.add ⟨rfl,rfl⟩) (.base e.symm)) k.2.2⟩

def Safe (C a p Z : Closed) :=
  ∀ x, Active C a p x → Shields Z (L ·ₗ x) x

open FeedbackReturn.Test Data D Histories

theorem rule {f g j k : Closed → Closed → D → Closed}
    (m : made f) (t : made g) (s : made j) (v : made k) :
    cert (fun x y d => Extend (f x y d) (g x y d) (j x y d) (k x y d)) := by
  obtain ⟨f,h,i⟩ := m
  obtain ⟨g,l,o⟩ := t
  obtain ⟨j,w,u⟩ := s
  obtain ⟨k,b,r⟩ := v
  refine ⟨fun x d => TheoryReturn.Search.verify (f x) (g x) (j x) (k x) d,
    TheoryReturn.Search.build (h.after (.left .input)) (l.after (.left .input))
      (w.after (.left .input)) (b.after (.left .input)) (.right .input),?_⟩
  intro x y d
  dsimp only
  rw [i,o,u,r]
  exact TheoryReturn.Search.verifyIff

/-- A second guard protects the entire class at once. -/
theorem choose (d : Probe C a p) : ∃ Z, OpenLabels.Wait.Zero Z ∧ Safe C a p Z := by
  let u := fun e => P C ·ₗ Interpret.term e
  let test := fun (x y : Closed) (e : D) =>
    Extend a p a (u e) ∧ Extend a (u e) a p ∧ Extend x y (L ·ₗ u e) (u e)
  have v : made (fun _ _ e => u e) := (made.fixed _).ap (.term .input)
  have ck : cert test := (rule (.fixed _) (.fixed _) (.fixed _) v).both
    ((rule (.fixed _) v (.fixed _) (.fixed _)).both (GuardChain.derivation ((made.fixed _).ap v) v))
  have no : ∀ x y e, Beta x y → ¬ test x y e := by
    rintro x y e h ⟨k,l,t⟩
    exact proper d (x := u e) ⟨⟨_,.refl⟩,k,l⟩ (collapse h t)
  obtain ⟨z,t,b⟩ := oneTest ck no
  refine ⟨z,t,?_⟩
  intro x k y r
  obtain ⟨w,h⟩ := k.1
  obtain ⟨j,f⟩ := Interpret.covers w
  obtain ⟨l,g⟩ := Interpret.covers y
  have e : Beta x (u j) := h.trans (.app .refl f.symm)
  have q := exchangeRight e k
  exact b l j ⟨q.2.1,q.2.2,along (generated _) (Equations.replace g.symm r) (.app .refl e) e⟩

end FrontierResearch.DefaultAction.Protection
