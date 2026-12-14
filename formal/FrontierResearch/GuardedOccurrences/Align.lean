import FrontierResearch.GuardedOccurrences.Terminal

/-! A common open reduct for every member of a finite list. Either the
    final abstractions agree literally or each contains a whole input reduct. -/
namespace FrontierResearch.GuardedOccurrences.Align
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Terminal Generator FiniteSections.Live
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

open ReturnedArguments.End (endAt)
open OpenLabels.Wait (Zero)
variable {a b : T Unit} {V W : Closed} {l : List Closed}

def Hits (b : T Unit) (Y : Closed) : Prop :=
  ∃ Z, Red Y Z ∧ Red Y (useAt b Z)

theorem Hits.after (h : Hits a Y) (d : Red a b) : Hits b Y := by
  obtain ⟨_,r,t⟩ := h
  exact ⟨_,r,t.trans (subRed _ d)⟩

theorem align (h : ActsOn F a) (p : ∀ Y ∈ l, Fixed F Y ∧ Zero Y) :
    ∃ b, Red a b ∧ ∀ Y ∈ l, Hits b Y := by
  induction l with
  | nil => exact ⟨_,.refl,by simp⟩
  | cons X xs ih =>
    obtain ⟨b,r,q⟩ := ih (fun Y k => p Y (.tail _ k))
    obtain ⟨f,z⟩ := p X (.head _)
    obtain ⟨_,u,c,t,v⟩ := LiteralCoverage.Spine.meet (m := b) z (((h.after r) X).symm.trans f)
    refine ⟨c,r.trans t,?_⟩
    intro Y k
    rcases List.mem_cons.mp k with rfl | k
    · exact ⟨_,u,v⟩
    · exact (q Y k).after t

theorem common (fin : ¬ Infinite F) (x : Fixed F X) (z : Zero X)
    (h : ActsOn F a) (p : ∀ Y ∈ l, Fixed F Y) :
    ∃ b u, Red a b ∧ tip b = lam u ∧ ∀ Y ∈ l, Hits b Y := by
  obtain ⟨_,r,q⟩ := align h (fun Y k => ⟨p Y k,zeros fin x z (p Y k)⟩)
  obtain ⟨b,u,t,v⟩ := lastBinder fin x z (h.after r)
  exact ⟨b,u,r.trans t,v,fun Y k => (q Y k).after t⟩

theorem finalSub (m : T A) (s : A → Closed) {u : T (Option A)} (e : tip m = lam u) :
    endAt (sub s m) = sub s (lam u) := by
  cases m with
  | var => cases e
  | lam =>
    cases e
    simp [sub,endAt]
  | app l r =>
    rw [sub,endAt]
    exact finalSub r s e
termination_by m

theorem alternatives (m : T A) {s t : A → T B}
    (p : ∀ j, s j = t j ∨ s j = closedIn X) :
    sub s m = sub t m ∨ Part X (sub s m) := by
  induction m generalizing B with
  | var j =>
    rcases p j with h | h
    · exact .inl h
    · rw [sub,h]
      exact .inr .here
  | app _ _ l r =>
    rcases l p with a | t
    · rcases r p with b | t
      · left
        rw [sub,sub,a,b]
      · exact .inr (.right t)
    · exact .inr (.left t)
  | lam _ ih =>
    have q (j : Option _) : up s j = up t j ∨ up s j = closedIn X := by
      cases j with
      | none => exact .inl rfl
      | some j =>
        rcases p j with a | a
        · left; rw [up,up,a]
        · right; rw [up,a,Basic.closedRen]
    rcases ih q with e | w
    · exact .inl (congrArg lam e)
    · exact .inr (.under w)

def EndsAt (X V : Closed) := ∃ R, Red X R ∧ endAt R = V

def EndCopy (X : Closed) := ∃ R S, Red X R ∧ Red X S ∧ Part S (endAt R)

theorem list (fin : ¬ Infinite F) (x : Fixed F X) (z : Zero X)
    (p : ∀ Y ∈ l, Fixed F Y) :
    (∃ V, ∀ Y ∈ l, EndsAt Y V) ∨ ∀ Y ∈ l, EndCopy Y := by
  obtain ⟨b,u,_,e,q⟩ := common fin x z (acts F) p
  by_cases k : ∀ D E : Closed, useAt (lam u) D = useAt (lam u) E
  · left
    refine ⟨useAt (lam u) I,?_⟩
    intro Y t
    obtain ⟨D,_,v⟩ := q Y t
    exact ⟨_,v,(finalSub b _ e).trans (k D I)⟩
  · right
    intro Y t
    obtain ⟨D,w,v⟩ := q Y t
    refine ⟨_,D,v,w,?_⟩
    unfold useAt
    rw [finalSub b _ e]
    apply Classical.byContradiction
    intro f
    have g (E : Closed) : useAt (lam u) D = useAt (lam u) E := by
      apply Or.resolve_right (alternatives (X := D) _ ?_) f
      exact fun _ => .inr (closedSelf D).symm
    exact k (fun A B => (g A).symm.trans (g B))

theorem different (x : Fixed F X) (y : Fixed F Y) (z : Zero X) (h : ¬ EndCopy X)
    (d : ∀ V, EndsAt X V → ¬ EndsAt Y V) : Infinite F := by
  apply Classical.byContradiction
  intro fin
  have p : ∀ U ∈ [X,Y], Fixed F U := by
    intro U a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl | rfl
    · exact x
    · exact y
  rcases list fin x z p with ⟨V,s⟩ | s
  · exact d V (s X (by simp)) (s Y (by simp))
  · exact h (s X (by simp))

theorem normalEnd (z : Zero X) (p : ∀ U, Red X U → normal (endAt U) = true) :
    ¬ EndCopy X := by
  rintro ⟨R,S,a,b,h⟩
  exact OpenLabels.Parts.nonnormal (fun _ t => z _ (b.trans t))
    (OpenLabels.Parts.normalPart h (p R a))

theorem tags (x : Fixed F X) (y : Fixed F Y) (z : Zero X)
    (a : ∀ U, Red X U → endAt U = V) (b : ∀ U, Red Y U → endAt U = W)
    (p : normal V = true) (d : V ≠ W) : Infinite F := by
  apply different x y z
  · exact normalEnd z (fun U u => (a U u).symm ▸ p)
  · rintro T ⟨_,r,e⟩ ⟨_,s,f⟩
    exact d (((a _ r).symm.trans e).trans (f.symm.trans (b _ s)))

end FrontierResearch.GuardedOccurrences.Align
