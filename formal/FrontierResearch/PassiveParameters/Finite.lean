import FrontierResearch.PassiveParameters.Budget

namespace FrontierResearch.PassiveParameters.Finite
open T Relevant Bohm OpenLabels.Wait Frames Preserve Project Collapse Budget
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {S R : Closed → Prop} {X Y U V F G : Closed}
variable {m n : T A} {b c : Prop}

/-- At each fixed position the contents can meet at most one numeral. -/
theorem limit (m : T A) :
    ∃ k, ∀ i ≥ k, ∀ U, m = tag U → ¬ Beta (witness i) U := by
  by_cases h : ∃ j U, m = tag U ∧ Beta (witness j) U
  · obtain ⟨j,U,e,q⟩ := h
    refine ⟨j+1,?_⟩
    intro i hi V a b
    have r := tagInj (e.symm.trans a)
    subst V
    have t := witnessDistinct _ _ (q.trans b.symm)
    omega
  · exact ⟨0,fun i _ U a b => h ⟨i,U,a,b⟩⟩

theorem bounded (m : T A) :
    ∃ k, ∀ i ≥ k, ∀ b, Frame S (witness i) m b → ¬ b := by
  induction m with
  | var x =>
    refine ⟨0,?_⟩
    intro i hi b h k
    generalize eq : var x = w at h
    cases h with
    | slot | leaf => exact k
    | _ => cases eq
  | lam t ih =>
    obtain ⟨j,a⟩ := ih
    refine ⟨j,?_⟩
    intro i hi b h k
    generalize eq : lam t = w at h
    cases h with
    | slot => exact k
    | bind _ g => cases eq; exact a i hi _ g k
    | _ => cases eq
  | app l t ih jh =>
    obtain ⟨j,a⟩ := ih
    obtain ⟨k,u⟩ := jh
    obtain ⟨p,v⟩ := limit (l ·ₗ t)
    refine ⟨j+k+p,?_⟩
    intro i hi b h w
    generalize eq : l ·ₗ t = z at h
    cases h with
    | slot => exact w
    | ink e => exact v i (by omega) _ eq e
    | ap g f =>
      cases eq
      exact w.elim (a i (by omega) _ g) (u i (by omega) _ f)
    | _ => cases eq

theorem invisible (S : Closed → Prop) (U : Closed) :
    ∃ k, ∀ i ≥ k, ¬ Visible S (witness i) U := by
  obtain ⟨k,g⟩ := bounded (S := S) (closedIn U : T Unit)
  refine ⟨k,?_⟩
  rintro i hi ⟨A,b,f,h⟩
  have a := rename f (fun _ => ())
  rw [closeRen] at a
  exact g i hi _ a h

theorem freshFor (Y : Closed) : ∃ k, ∀ i ≥ k, ¬ Beta (witness i) Y := by
  obtain ⟨k,h⟩ := limit (tag Y : Closed)
  exact ⟨k,fun i hi => h i hi Y rfl⟩

theorem late (l : List Closed) (back : ∀ U ∈ l, ∃ Y, Returns S U Y) :
    ∃ k, ∀ i ≥ k, ∀ U ∈ l, ¬ Visible (closure S) (witness i) U ∧
      ∃ Y, ¬ Beta (witness i) Y ∧ Returns S U Y := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons V l ih =>
    obtain ⟨Y,q⟩ := back V (.head _)
    obtain ⟨j,a⟩ := freshFor Y
    obtain ⟨k,u⟩ := invisible (closure S) V
    obtain ⟨p,v⟩ := ih (fun U h => back U (.tail _ h))
    refine ⟨j+k+p,?_⟩
    intro i hi U h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨u i (by omega),Y,a i (by omega),q⟩
    · exact v i (by omega) U h

theorem misses (l : List Closed) (s : Zeros (· ∈ l))
    (back : ∀ U ∈ l, ∃ Y, Returns (· ∈ l) U Y) :
    ∃ k, ∀ i ≥ k, ¬ Seen (closure (· ∈ l)) (witness i) := by
  obtain ⟨k,g⟩ := late l back
  refine ⟨k,?_⟩
  intro i hi h
  obtain ⟨U,u,v⟩ := immediate s (fun W w => (g i hi W w).2) h
  exact (g i hi U u).1 v

/-- No finiteness assumption on the reducts. The return paths
need only exist, with no prescribed bound on their length. -/
theorem infiniteOfReturns (l : List Closed) (s : Zeros (· ∈ l))
    (back : ∀ U ∈ l, ∃ Y, Returns (· ∈ l) U Y)
    (p : Plain (closure (· ∈ l)) G) (e : Beta F G) : Infinite F := by
  obtain ⟨k,m⟩ := misses l s back
  exact Collapse.infinite (pool s) p e (m k (Nat.le_refl _))

end FrontierResearch.PassiveParameters.Finite
