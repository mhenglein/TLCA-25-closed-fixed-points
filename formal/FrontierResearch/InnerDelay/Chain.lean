import FrontierResearch.InnerDelay.Escape

/-! A single class must be remote even from programs exposing a
new literal output forever. No decision procedure for these is needed. -/
namespace FrontierResearch.InnerDelay.Chain
open Inside Paths After Drop Escape
open T Stages Directed Directed.Budget Directed.Project
set_option autoImplicit false
variable {c : Data} {B : Closed → Prop} {X Y : Closed} {b i h r : Nat}

def Continues (c : Data) (B : Closed → Prop) :=
  ∀ X, B X → ∃ Y, B Y ∧ WeakHead.Path X (output c Y)

theorem free (p : WeakHead.Path X (output c Y)) : Price c b X Y := by
  rw [output,outBody] at p
  refine ⟨_,p,?_⟩
  rw [output,outBody]
  exact ⟨_,pad .done (Nat.zero_le b),.refl⟩

theorem extend (p : Continues c B) (d : Covers c (fun X => End c X) b) :
    Covers c (fun X => End c X ∨ B X) b := by
  refine ⟨fun _ e => .inl e,?_⟩
  intro Z z f
  rcases z with e|q
  · obtain ⟨u,Y,a,y,k⟩ := d.step Z e f
    exact ⟨u,Y,a,.inl y,k⟩
  · obtain ⟨Y,y,t⟩ := p _ q
    obtain ⟨u,a,k⟩ := free (b := b) t
    exact ⟨u,Y,a,.inr y,k⟩

theorem escapeChain (p : Continues c B)
    (q : ∀ Z, End c Z → Fixed (classifier c) Z → ∃ Y, B Y ∧ Price c b Z Y) :
    ∃ f : Nat → Closed, (∀ i, Fixed (classifier c) (f i)) ∧
      (∀ i j, Beta (f i) (f j) → i = j) ∧
      ∀ i Y, End c Y ∨ B Y → ¬ Beta (f i) Y := by
  apply escape (b := b)
  refine ⟨fun _ e => .inl e,?_⟩
  intro Z z f
  rcases z with e|t
  · obtain ⟨Y,y,u,a,k⟩ := q _ e f
    exact ⟨u,Y,a,.inr y,k⟩
  · obtain ⟨Y,y,t⟩ := p _ t
    obtain ⟨u,a,k⟩ := free (b := b) t
    exact ⟨u,Y,a,.inr y,k⟩

theorem distance {X : Closed} (p : Continues c B) (x : B X) (l : 0 < h)
    (z : Near c h r Y) {i : Nat} (d : Compare i (Inside.point c h) X) :
    r+h ≤ i := by
  obtain ⟨T,t,a⟩ := p _ x
  obtain ⟨k,e,w|w⟩ := follow d (free (b := 0) a)
  · have g : k < i := by omega
    have y := distance p t l z w
    omega
  · have y := z.2.2 _ w
    omega
termination_by i

theorem away (p : Continues c B) (x : B X) (z : Near c h r Y)
    {u : Body} (t : WeakHead.Path Y (lam u)) (d : Compare i (lam u) X) :
    h ≤ i := by
  by_cases l : 0 < h
  · have y := distance p x l z ((skip z.2.1 t).right d)
    omega
  · omega

end FrontierResearch.InnerDelay.Chain
