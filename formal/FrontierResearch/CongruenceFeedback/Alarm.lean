import FrontierResearch.CongruenceFeedback.Variable

/-! Test a whole triggering proof and one of its consequences by two independent finite certificates. -/
namespace FrontierResearch.CongruenceFeedback.Alarm
open T Data D Histories RawChange.Ground RepresentedActions TestPair _root_.FrontierResearch.CongruenceFeedback.Guard
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

def params (d : D) :=
  p (syntaxOf (Interpret.term (l d))) (syntaxOf (Interpret.term (l (r d))))

def check (j ab d : D) := EnumData.andD
  (Variable.verify (p j (params d)) (l (r (r d))))
  (Certificate.search (params d) ab (r (r (r d))))

theorem build {f g h} (a : Build f) (b : Build g) (c : Build h) :
    Build (fun d => check (f d) (g d) (h d)) := by
  have t : Build (fun d => params (h d)) :=
    .pair (Interpret.codeBuild.after c.left) (Interpret.codeBuild.after c.right.left)
  have u := Variable.test.two (.pair a t) c.right.right.left
  have v := Certificate.build (Equations.runBuild.two c.right.right.right.left
    (.pair t c.right.right.right.right.left)) b c.right.right.right.right.right
  exact .casesD u (.casesD v (.fixed _) (.fixed _)) (.fixed _)

theorem correct (J a b : Closed) :
    Fires J a b ↔ ∃ d, check (syntaxOf J) (syntaxOf (a ·ₗ b)) d = z := by
  constructor
  · rintro ⟨x,y,u,v⟩
    obtain ⟨i,g⟩ := Interpret.covers x
    obtain ⟨j,h⟩ := Interpret.covers y
    obtain ⟨t,m⟩ := (Variable.accepts _ _ _).mp (Guard.move u .refl g.symm h.symm g.symm h.symm)
    obtain ⟨s,n⟩ := Certificate.check.mp (Certificate.move v g.symm h.symm .refl .refl)
    exact ⟨p i (p j (p t s)),(EnumData.and_ok _ _).mpr ⟨m,n⟩⟩
  · rintro ⟨d,e⟩
    obtain ⟨u,v⟩ := (EnumData.and_ok _ _).mp e
    exact ⟨Interpret.term (l d),Interpret.term (l (r d)),
      (Variable.accepts _ _ _).mpr ⟨_,u⟩,Certificate.check.mpr ⟨_,v⟩⟩

theorem search : Diagonal.Searchable Fires := by
  intro J a b x y h
  obtain ⟨j,c,g⟩ := x
  obtain ⟨u,m,v⟩ := app y h
  refine ⟨fun d s => check (j d) (u d) s,
    build (c.after (.left .input)) (m.after (.left .input)) (.right .input),?_⟩
  intro p q
  dsimp only
  rw [g,v]
  exact correct _ _ _

variable {P Q : Check}

theorem union (lft : Find P) (rgt : Find Q) : Find fun a b => P a b ∨ Q a b := by
  obtain ⟨f,m,h⟩ := lft
  obtain ⟨g,n,u⟩ := rgt
  let t := fun x d => pick (l d) (f x (r d)) (g x (r d))
  refine ⟨t,.casesD (.left (.right .input)) (m.two (.left .input) (.right (.right .input)))
    (n.two (.left .input) (.right (.right .input))),?_⟩
  intro a b
  dsimp only
  rw [h,u]
  constructor
  · rintro (⟨s,e⟩|⟨s,e⟩)
    · exact ⟨p z s,e⟩
    · exact ⟨p (p z z) s,e⟩
  · rintro ⟨d,e⟩
    unfold t at e
    cases w : l d with
    | z => rw [w] at e; exact .inl ⟨_,e⟩
    | p _ _ => rw [w] at e; exact .inr ⟨_,e⟩

end FrontierResearch.CongruenceFeedback.Alarm
