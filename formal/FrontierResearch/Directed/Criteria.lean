import FrontierResearch.Directed.Separate

/-! Two sufficient conditions. The representatives in the finite list
    need not be fixed. The equation in the second test is genuinely open. -/
namespace FrontierResearch.Directed.Criteria
open T Stages Budget Project Separate
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {d : List Closed} {r b : Nat} {X Y : Closed}

theorem extend (h : Compare r X Y) (e : r ≤ b) : Compare b X Y := by
  obtain ⟨_,p,q⟩ := h
  exact ⟨_,pad p e,q⟩

theorem finiteCost (c : Data) (d : List Closed) :
    ∃ b, ∀ Z ∈ d, Fixed (classifier c) Z → Compare b Z (Shorten.out (body c) Z) := by
  induction d with
  | nil => exact ⟨0,by simp⟩
  | cons t ts ih =>
    obtain ⟨b,h⟩ := ih
    by_cases f : Fixed (classifier c) t
    · obtain ⟨i,l⟩ := compareIff.mp (f.symm.trans (Beta.root (m := lam (body c))))
      refine ⟨i+b,?_⟩
      intro Z z p
      rcases List.mem_cons.mp z with rfl|z
      · exact extend l (by omega)
      · exact extend (h Z z p) (by omega)
    · refine ⟨b,?_⟩
      intro Z z p
      rcases List.mem_cons.mp z with rfl|z
      · exact (f p).elim
      · exact h Z z p

/-- A bound to some member of a finite list suffices on fixed ends alone. -/
theorem finiteCover (h : ∀ Z, End c Z → Fixed (classifier c) Z →
    ∃ U ∈ d, Compare r Z U) :
    ∃ k, Covers c (fun Z => End c Z ∨ Z ∈ d) k := by
  obtain ⟨b,l⟩ := finiteCost c d
  refine ⟨r+b,fun _ e => .inl e,?_⟩
  intro Z z f
  rcases z with e | z
  · obtain ⟨U,u,p⟩ := h Z e f
    exact ⟨U,.inr u,p.right (l U u (Payload.fixedOfBeta f p.sound))⟩
  · exact ⟨Z,.inr z,extend (l Z z f) (by omega)⟩

theorem finiteInfinite (h : ∀ Z, End c Z → Fixed (classifier c) Z →
    ∃ U ∈ d, Compare r Z U) : Infinite (classifier c) := by
  obtain ⟨_,g⟩ := finiteCover h
  exact infinite g

/-- The variable a is fresh for the two closed operators. -/
def Equation (c : Data) :=
  Beta (w c.e ·ₗ a) (w (classifier c) ·ₗ (w c.e ·ₗ a))

theorem openCost (h : Equation c) :
    ∃ r, ∀ t : Closed, Compare r (c.e ·ₗ t) (classifier c ·ₗ (c.e ·ₗ t)) := by
  obtain ⟨i,u,l,q⟩ := compareIff.mp h
  refine ⟨i,?_⟩
  intro t
  have f : ∀ {m n : Body}, Par m n → Par (sub (plug t) m) (sub (plug t) n) :=
    fun p => p.subst (fun _ => .refl _)
  have e := Budget.map _ f l
  have g := Red.map f q
  simp only [w,a,sub,cancel,plug] at e g
  exact ⟨_,e,g⟩

theorem openCover (h : Equation c) : ∃ k, Covers c (End c) k := by
  obtain ⟨r,l⟩ := openCost h
  refine ⟨r+1,fun _ t => t,?_⟩
  intro Z z _
  have p : Compare r Z (classifier c ·ₗ Z) := by
    rcases z with ⟨k,rfl|rfl⟩ <;> exact l _
  have u : Compare 1 (classifier c ·ₗ Z) (Shorten.out (body c) Z) :=
    ⟨_,.more (.root (.refl _) (.refl _)) .done,.refl⟩
  exact ⟨Z,z,p.right u⟩

theorem openInfinite (h : Equation c) : Infinite (classifier c) := by
  obtain ⟨_,d⟩ := openCover h
  exact infinite d

end FrontierResearch.Directed.Criteria
