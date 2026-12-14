import FrontierResearch.ReturnedArguments.Slots
import FrontierResearch.ReturnedArguments.Read

/-! Exact node costs at a joint reduct. Pending substitutions in a slot
presentation cannot reduce the cost below that of its raw form. -/
namespace FrontierResearch.ReturnedArguments.Mass
open T Recurrence FrontierResearch.Slots
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {m p x y u v : T A}

def cost := 2 * nodes (w : Closed) + 3

theorem base (x y : T A) : nodes (enc x y) = nodes x + nodes y + cost := by
  have a : nodes (w : T A) = nodes (w : Closed) := rfl
  simp only [enc,nodes,a,cost]
  omega

theorem cover (m : T A) : nodes (wrap m) = nodes m + 3 := by
  simp only [wrap,nodes,nodesRen]
  omega

theorem lower (h : Shape x y m) : nodes x + nodes y + cost ≤ nodes m := by
  induction h with
  | raw => rw [base]; exact Nat.le_refl _
  | both _ _ _ ih =>
    rw [nodes,nodes,nodes,nodes,cover]
    omega
  | one _ _ ih =>
    rw [nodes,nodes,cover]
    rw [nodesRen] at ih
    omega
  | layer _ ih =>
    rw [cover]
    omega

def Least (m p : T A) (k : Nat) :=
  (∃ t, Red m t ∧ Red p t ∧ nodes t = k) ∧ ∀ t, Red m t → Red p t → k ≤ nodes t

theorem exactPair (a : Least x u i) (b : Least y v j) :
    Least (enc x y) (enc u v) (i+j+cost) := by
  constructor
  · obtain ⟨l,h,g,rfl⟩ := a.1
    obtain ⟨r,s,t,rfl⟩ := b.1
    exact ⟨enc l r,Red.app (Red.app .refl h) s,
      Red.app (Red.app .refl g) t,base _ _⟩
  intro d k f
  obtain ⟨_,_,e,z,q⟩ := (Shape.raw _ _).follow k
  obtain ⟨_,_,c,g,w⟩ := (Shape.raw _ _).follow f
  obtain ⟨rfl,rfl⟩ := q.det w rfl
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (a.2 _ e c) (b.2 _ z g))
    (Nat.le_refl cost)) (lower q)


theorem wrapped (h : Least m p k) : Least (wrap m) (wrap p) (k+3) := by
  constructor
  · obtain ⟨u,e,f,rfl⟩ := h.1
    exact ⟨_,wrapRed e,wrapRed f,cover _⟩
  intro q r s
  have drain (a t : T A) (g : Red (wrap a) t) : ∃ z, Red a z ∧ t = wrap z := by
    generalize e : wrap a = v at g
    induction g generalizing a with
    | refl => exact ⟨_,.refl,e.symm⟩
    | step j _ ih =>
      cases e
      obtain ⟨_,l,rfl⟩ := wrapStep j
      obtain ⟨_,d,b⟩ := ih _ rfl
      exact ⟨_,.step l d,b⟩
  obtain ⟨_,l,rfl⟩ := drain _ _ r
  obtain ⟨_,d,e⟩ := drain _ _ s
  cases wrapInj e
  rw [cover]
  exact Nat.add_le_add (h.2 _ l d) (Nat.le_refl _)

theorem existsLeast (h : Beta m p) : ∃ k, Least m p k := by
  obtain ⟨q,l,r⟩ := churchRosser.mp h
  suffices ∀ n, nodes q ≤ n → ∃ k, Least m p k from this _ (Nat.le_refl _)
  intro n
  induction n generalizing q with
  | zero =>
    intro le
    exact ⟨_,⟨q,l,r,rfl⟩,fun _ _ _ => Nat.le_trans le (Nat.zero_le _)⟩
  | succ n ih =>
    intro le
    by_cases small : ∃ u, Red m u ∧ Red p u ∧ nodes u ≤ n
    · obtain ⟨u,x,y,a⟩ := small
      exact ih u x y a
    exact ⟨_,⟨q,l,r,rfl⟩,fun u e f =>
      Nat.le_trans le (Nat.lt_of_not_ge (fun t => small ⟨u,e,f,t⟩))⟩


end FrontierResearch.ReturnedArguments.Mass
