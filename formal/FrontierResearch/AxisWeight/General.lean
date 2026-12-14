import FrontierResearch.AxisWeight.Responses

/-! A necessary condition for arbitrary C016 at n = 1. The witness
    can depend on the operation. The sequence w can be fixed first. -/
namespace FrontierResearch.AxisWeight.General
open T Slots Projection SwapLabels OpenLabels.Wait Responses
open _root_.FrontierResearch.ZeroReturn.Sequence (Universal cancelBoth)
open _root_.FrontierResearch.ZeroReturn.Probes (cong)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C R M B X Y t : Closed} {w : Nat → Closed} {i j : Nat}

def stimulus (C t X B : Closed) := out C (t ·ₗ X) (t ·ₗ B)
def diagonal (C : Closed) := out C ident ident

theorem plain {a b x y : Closed} (e : Realizes 1 C)
    (a₀ : Zero a) (d : ¬ Beta a b) (l : Beta (out C a b) (out C x y)) :
    Beta a x ∧ Beta b y := by
  rcases (e _ _ _ _).mp (recover l).1 with k|k|⟨_,k,_⟩
  · exact k
  · exact (d k.1).elim
  · rcases k with k|k <;> exact (Leak.notNormal a₀ _ k.1).elim

theorem proper (e : Realizes 1 C) (z : Zero t) (n : ¬ Beta X B) :
    ¬ Fixed L (stimulus C t X B) := by
  intro h
  have d : ¬ Beta (t ·ₗ X) (t ·ₗ B) := fun a => n (Guard.app z a)
  exact d (plain e (slotZero z X) d (h.symm.trans (swap _ _))).1

theorem symmetric (C : Closed) : Fixed L (diagonal C) := swap _ _

theorem disjoint (e : Realizes 1 C) (s : Universal w)
    (d : ¬ Beta X B)
    (h : Beta (stimulus C (w i) X B) (stimulus C (w j) Y B) ∨
      Beta (stimulus C (w i) X B) (L ·ₗ stimulus C (w j) Y B)) :
    i = j := by
  have z := s.1 i
  have u : ¬ Beta (w i ·ₗ X) (w i ·ₗ B) := fun a => d (Guard.app z a)
  have m {a b : Closed} (k : Beta (stimulus C (w i) X B) (out C (w j ·ₗ a) b)) :
      Beta (w i) (w j) :=
    (cancelBoth z (s.1 j) (plain e (slotZero z _) u k).1).1
  apply s.2.1 i j
  rcases h with a|a
  · exact .inl (cong (m a))
  · exact .inl (cong (m (a.trans (swap _ _))))

def Works (C M t B X : Closed) :=
  InRange C X ∧ ¬ Beta X B ∧ ¬ Fixed L (stimulus C t X B) ∧
    Beta (M ·ₗ X ·ₗ stimulus C t X B) X

def Outputs (w : Nat → Closed) (C M B : Closed) :=
  ∃ (x : Nat → Closed) (n : Nat), (∀ i ≥ n, Works C M (w i) B (x i)) ∧
    ∀ i j, n ≤ i → n ≤ j →
      (Beta (stimulus C (w i) (x i) B) (stimulus C (w j) (x j) B) ∨
        Beta (stimulus C (w i) (x i) B) (L ·ₗ stimulus C (w j) (x j) B)) → i = j

theorem allExcept (e : Realizes 1 C) (d : Retracts C R) (m : Maps C M)
    (s : Universal w) :
    ∃ a, InRange C a ∧ ∀ b, ¬ Beta a b → Outputs w C M b := by
  refine ⟨atConstant C R M,
    (reacts d m (const ident) ident).1.transport (baseline C R M _).symm,?_⟩
  intro b h
  obtain ⟨n,a⟩ := tail s h b
  refine ⟨fun i => answer C R M (w i) b,n,?_,?_⟩
  · intro i k
    have l := reacts d m (w i) b
    exact ⟨l.1,a i k,proper e (s.1 i) (a i k),l.2⟩
  · exact fun i _ k _ u => disjoint e s (a i k) u

theorem required (e : Realizes 1 C) {U V : Closed} (l : Laws C U V)
    (s : Universal w) (m : Maps C M) :
    ∃ a, InRange C a ∧ ∀ b, ¬ Beta a b → Outputs w C M b :=
  allExcept e (sufficient e l) m s

def LeftUnit (C M : Closed) :=
  ∀ y, InRange C y → Beta (M ·ₗ diagonal C ·ₗ y) y

theorem notUnit (m : LeftUnit C M) (h : Works C M t B X) : ¬ Beta X (diagonal C) := by
  intro a
  have g : Beta (stimulus C t X B) (diagonal C) :=
    (m _ (onRange _ _ _)).symm.trans
      ((Beta.app (.app .refl a.symm) .refl).trans (h.2.2.2.trans a))
  exact h.2.2.1 ((Beta.app .refl g).trans ((symmetric C).trans g.symm))

/-- The first projection meets the range condition with no return map.
    It can give many different stimuli while keeping the response fixed. -/
theorem control (C : Closed) : Maps C Factor.K := by
  intro x y l _
  exact l.transport ((Beta.app .root .refl).trans (constApply x y))

theorem repeated (e : Realizes 1 C) (s : Universal w) (b : ¬ Beta X B)
    (h : InRange C X) (i : Nat) : Works C Factor.K (w i) B X :=
  ⟨h,b,proper e (s.1 i) b,(Beta.app .root .refl).trans (constApply _ _)⟩

end FrontierResearch.AxisWeight.General
