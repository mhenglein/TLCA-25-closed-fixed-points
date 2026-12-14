import FrontierResearch.Links
import FrontierResearch.RepresentedActions.TestPair
import FrontierResearch.RawChange.Ground

/-! Print arbitrary certified pairs at literal classifier addresses, with both ends decoded independently. -/
namespace FrontierResearch.CongruenceFeedback.Printer
open T Data D Histories RawChange.Ground RepresentedActions
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

def next (d : D) := p (EnumData.nextWord (l d)) z
def side (d : D) := p (l d) (p z z)

def code (f : D → D) (d : D) :=
  let ends := f (EnumData.decode (l d))
  pick (r d) (l ends) (r ends)

theorem printer {f : D → D} (h : Build f) :
    ∃ c : Stages.Data, ∀ i, let d := f (EnumData.decode (EnumData.word i))
      Beta (Stages.entry c i) (Interpret.term (l d)) ∧
      Beta (Stages.twice c i) (Interpret.term (r d)) := by
  have b := h.after (EnumData.decodeBuild.after (.left .input))
  have a : Build (code f) := .casesD (.right .input) b.left b.right
  have s : Build next := .pair (EnumData.nextBuild.after (.left .input)) (.fixed _)
  have u : Build side := .pair (.left .input) (.fixed _)
  obtain ⟨P,v⟩ := buildSound a
  obtain ⟨S,w⟩ := buildSound s
  obtain ⟨D,q⟩ := buildSound u
  let e := plugArg Interpret.read P
  let m : Stages.Data := ⟨e,S,D,lit (p z z)⟩
  have index (i : Nat) : Beta (Stages.index m i) (lit (p (EnumData.word i) z)) := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact (Beta.app (Beta.refl (m := S)) ih).trans (w _)
  have read (x : Closed) (d : Data.D) (t : Beta x (lit d)) :
      Beta (e ·ₗ x) (Interpret.term (code f d)) :=
    (argEq _ _ _).trans ((Beta.app .refl ((Beta.app .refl t).trans (v d))).trans
      (Interpret.readSound _))
  exact ⟨m,fun i => ⟨read _ _ (index i),read _ _ ((Beta.app .refl (index i)).trans (q _))⟩⟩

variable {P : Rel}

def Stable (P : Rel) :=
  ∀ {a b x y}, Beta a x → Beta b y → P a b → P x y

def Emits (P : Rel) (m : Stages.Data) :=
  (∀ i, P (Stages.entry m i) (Stages.twice m i) ∨ Beta (Stages.entry m i) (Stages.twice m i)) ∧
  ∀ x y, P x y → ∃ i, Beta (Stages.entry m i) x ∧ Beta (Stages.twice m i) y

theorem printAll (s : TestPair.Find P) (t : Stable P) : ∃ m, Emits P m := by
  obtain ⟨g,h,b⟩ := s
  let test := fun d => g (p (syntaxOf (Interpret.term (l (l d))))
    (syntaxOf (Interpret.term (r (l d))))) (r d)
  let f := fun d => pick (test d) (l d) (p z z)
  have u : Build test := h.two (.pair (Interpret.codeBuild.after (.left (.left .input)))
    (Interpret.codeBuild.after (.right (.left .input)))) (.right .input)
  obtain ⟨m,v⟩ := printer (f := f) (.casesD u (.left .input) (.fixed _))
  refine ⟨m,?_,?_⟩
  · intro i
    let d := EnumData.decode (EnumData.word i)
    have e := v i
    change Beta _ (Interpret.term (l (pick (test d) (l d) (p z z)))) ∧
      Beta _ (Interpret.term (r (pick (test d) (l d) (p z z)))) at e
    cases j : test d with
    | z =>
      rw [j] at e
      exact .inl (t e.1.symm e.2.symm ((b _ _).mpr ⟨_,j⟩))
    | p _ _ =>
      rw [j] at e
      exact .inr (e.1.trans e.2.symm)
  intro x y e
  obtain ⟨a,p₁⟩ := Interpret.covers x
  obtain ⟨c,p₂⟩ := Interpret.covers y
  obtain ⟨k,n⟩ := (b _ _).mp (t p₁.symm p₂.symm e)
  obtain ⟨i,r⟩ := EnumData.covers (p (p a c) k)
  have w := v i
  have j : f (p (p a c) k) = p a c := by
    change pick (g (p (syntaxOf (Interpret.term a)) (syntaxOf (Interpret.term c))) k) _ _ = _
    rw [n]; rfl
  dsimp only at w
  rw [r,j] at w
  exact ⟨i,w.1.trans p₁,w.2.trans p₂⟩

end FrontierResearch.CongruenceFeedback.Printer
