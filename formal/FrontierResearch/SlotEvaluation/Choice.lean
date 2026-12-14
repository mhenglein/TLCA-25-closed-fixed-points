import FrontierResearch.SlotEvaluation.Expose

/-! A slot at one constant abstraction determines two readers on every
abstraction with a slot result. A field starting at Ω must stay at Ω or apply
the argument once, with one fixed expression for its input. -/
namespace FrontierResearch.SlotEvaluation.Choice
open T Factor BohmSeed Bohm Recurrence Probes Slots Change Expose
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

abbrev Body := T (Option Empty)
variable {a b c d m n t f : T A} {D : Closed}

def expand (f : T A) := lam (ren some f ·ₗ var none)

theorem expandSub (f : T A) {B : Type} (s : A → T B) :
    sub s (expand f) = expand (sub s f) := by
  rw [expand,sub,sub,shift]; rfl

theorem abstraction (b : Body) : Beta (expand (lam b)) (lam b) :=
  .lam (Generator.openRed Red.refl).sound

def Call (D : Closed) : Body := closedIn D ·ₗ expand (var none)

theorem callEq (D X : Closed) : sub (plug X) (Call D) = D ·ₗ expand X := by
  rw [Call,sub,closedSub,closedSelf,expandSub]; rfl

theorem start (D : Closed) : Edit (var none) (closedIn (D ·ₗ const omegaTerm)) (Call D) :=
  .ap (.refl _ _) (.bind (.mark _ _))

theorem readers (u : Beta (D ·ₗ const omegaTerm) (enc X Y)) :
    ∃ U V : Closed, ∀ H a b : Closed, Beta (D ·ₗ expand H) (enc a b) →
      Beta (U ·ₗ H) a ∧ Beta (V ·ₗ H) b := by
  obtain ⟨_,_,c,d,_,_,_,_,r⟩ := inspect (start D) (a := closedIn X) (b := closedIn Y)
    (weaken u Empty.elim)
  refine ⟨lam c,lam d,?_⟩
  intro H a b v
  have g := r (plug H) (x := a) (y := b) (by rw [callEq]; exact v)
  exact ⟨Beta.root.trans g.1,Beta.root.trans g.2⟩

theorem toZero (u : Beta loopZero m) : Red m loopZero := by
  obtain ⟨_,v,h⟩ := churchRosser.mp u
  have k : Rigid (loopZero : T A) := inertRigid (s := fun _ : Unit => loopZero)
    (fun _ => .inr rfl) ()
  cases k.eq v
  exact h

theorem choose (u : Beta (D ·ₗ const omegaTerm) (enc omegaTerm Y)) :
    (∀ H a b : Closed, Beta (D ·ₗ expand H) (enc a b) → Beta a omegaTerm) ∨
    ∃ K : Closed, ∀ H a b : Closed, Beta (D ·ₗ expand H) (enc a b) →
      Beta a (H ·ₗ (K ·ₗ H)) := by
  obtain ⟨_,_,c,d,v,_,e,_,r⟩ := inspect (start D) (a := loopZero) (b := closedIn Y)
    (weaken u Empty.elim)
  obtain ⟨_,j,k⟩ := e.along (toZero v)
  have read (H a b : Closed) (t : Beta (D ·ₗ expand H) (enc a b)) :=
    (r (plug H) (x := a) (y := b) (by rw [callEq]; exact t)).1.symm.trans
      (instantiate j.sound (plug H))
  rcases k.zero with rfl|⟨x,rfl⟩
  · exact .inl read
  right
  refine ⟨lam x,?_⟩
  intro H a b t
  exact (read H a b t).trans (.app .refl Beta.root.symm)


end FrontierResearch.SlotEvaluation.Choice
