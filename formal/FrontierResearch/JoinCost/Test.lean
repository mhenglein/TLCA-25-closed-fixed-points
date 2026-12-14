import FrontierResearch.JoinCost.Loss
import FrontierResearch.FixedDescent.Live

/-! Any unbounded sample contains one fixed class with an unbounded
loss in one direction and a bounded loss in the other. No effectiveness
hypothesis on a proposed relation between the two losses is needed. -/
namespace FrontierResearch.JoinCost.Test
open T Directed.Budget FrontierResearch.JoinCost.Loss
open PeriodicOpen.Bounds (Meet)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F : Closed} {s : Nat → Nat} {b i j h k : Nat}

def Losses (F : Closed) (h k m n : Nat) :=
  Drop F (slow F h) (slow F k) m ∧ Drop F (slow F k) (slow F h) n

theorem repeated (a : ¬ Unique F) (w : ¬ Infinite F) (u : ∀ i, i ≤ s i) :
    ∃ j n, ∀ t, ∃ i m r, t < s i ∧ s j < s i ∧ t < m ∧ r ≤ n ∧
      Losses F (s i) (s j) m r := by
  obtain ⟨b,z⟩ := uniform (Zero.genuine a w)
  obtain ⟨j,d⟩ := FixedDescent.Live.repeated
    (s := fun i => slow F (s i)) (fun i => Directed.Delay.fixed _ _) w
  refine ⟨j,s j+b,fun t => ?_⟩
  obtain ⟨i,v,p⟩ := d (s j+b+t+1)
  have l := u i
  have e : s j < s i := by omega
  obtain ⟨m,x⟩ := measured F p.symm
  obtain ⟨r,y⟩ := measured F p
  have q := (z _ _ (Nat.ne_of_gt e) _ x).1
  have g := (z _ _ (Nat.ne_of_lt e) _ y).2
  exact ⟨i,m,r,by omega,e,by omega,g,x,y⟩

theorem envelope (f : Nat → Nat) (n : Nat) : ∃ t, ∀ m, m ≤ n → f m ≤ t := by
  induction n with
  | zero =>
    refine ⟨f 0,fun m h => ?_⟩
    rw [show m = 0 by omega]
    exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨t,g⟩ := ih
    refine ⟨t+f (n+1),fun m h => ?_⟩
    by_cases e : m = n+1
    · rw [e]; omega
    · have l := g m (by omega)
      omega

/-- For each earlier sample, any bound in terms of the reverse loss
suffices. The bound and the threshold may depend on the earlier index. -/
theorem infinite (a : ¬ Unique F) (u : ∀ i, i ≤ s i)
    (p : ∀ j, ∃ (t : Nat) (f : Nat → Nat), ∀ i, t < s i → s j < s i →
      ∀ m r, Losses F (s i) (s j) m r → m ≤ f r) :
    Infinite F := by
  apply Classical.byContradiction
  intro w
  obtain ⟨j,n,g⟩ := repeated a w u
  obtain ⟨t,f,c⟩ := p j
  obtain ⟨b,d⟩ := envelope f n
  obtain ⟨i,m,r,l,e,y,v,x⟩ := g (b+t)
  have k := c i (by omega) e m r x
  have h := d r v
  omega

def Total (X Y : Closed) (t : Nat) := ∃ i j, Meet i j X Y ∧ i+j = t

/-- The two savings can be charged at the same endpoint. -/
theorem total (f : Zero.Genuine F) :
    ∃ b, ∀ h k, h ≠ k → ∀ t,
      (Total (slow F h) (slow F k) t →
        ∃ v, t+b = v+(h+k) ∧ Total (F ·ₗ slow F h) (F ·ₗ slow F k) v) ∧
      (Total (F ·ₗ slow F h) (F ·ₗ slow F k) t →
        Total (slow F h) (slow F k) (t+b+(h+k))) := by
  obtain ⟨b,s⟩ := Grid.shift f
  refine ⟨b+b,fun h k d t => ⟨?_,?_⟩⟩
  · rintro ⟨i,j,m,e⟩
    obtain ⟨u,v,f,g,q⟩ := (s h k d i j).1 m
    exact ⟨u+v,by omega,u,v,q,rfl⟩
  · rintro ⟨i,j,m,e⟩
    exact ⟨_,_,(s h k d i j).2 m,by omega⟩

end FrontierResearch.JoinCost.Test
