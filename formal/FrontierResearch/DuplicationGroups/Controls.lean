import FrontierResearch.DuplicationGroups.Rigidity

/-! Different closed terms can give identical actions. Even an injective
    action preserving fixedness can fail coverage and move a padded point. -/
namespace FrontierResearch.DuplicationGroups.Controls
open T Stages Recurrence FiniteIterates Escapes
open FrontierResearch.Canonical (box inner outer data)
local infixl:70 " ·ₗ " => T.app
variable {c : Stages.Data} {t u v : Closed}

theorem selfMap (C : Closed) : Transfer.Maps C C (fun a => C ·ₗ a) (fun a => C ·ₗ a) := by
  have d : ∀ Z, Fixed C Z → Fixed C (C ·ₗ Z) := fun _ x => .app .refl x
  exact ⟨d,d,fun k => .app .refl k,fun k => .app .refl k,
    fun _ x => (d _ x).trans x,fun _ x => (d _ x).trans x⟩

theorem positive (m : Choices.Menu) :
    let C := outer (data m)
    ¬ Beta C ident ∧
    Transfer.Maps C C (fun a => C ·ₗ a) (fun a => C ·ₗ a) ∧
    Transfer.Maps C C (fun a => ident ·ₗ a) (fun a => ident ·ₗ a) ∧
    ∀ i, Beta (C ·ₗ candidate C i) (ident ·ₗ candidate C i) := by
  intro C
  exact ⟨Normal.bare (N := ident) rfl,selfMap C,Membership.identity C,
    fun i => (Rigidity.sameIndex m (selfMap C) (Membership.identity C) i).2.2⟩

theorem unlisted (m : Choices.Menu) (t : Closed) : ¬ Listed (data m) (Escapes.point (data m) t) := by
  rintro ⟨j,h⟩
  obtain ⟨W,w,d⟩ : ∃ W, Membership.Good (data m) W ∧ Beta (Escapes.point (data m) t) W := by
    rcases h with g|g
    · exact ⟨_,(Membership.lists _).first j,g⟩
    · exact ⟨_,(Membership.lists _).second j,g⟩
  obtain ⟨_,l,r⟩ := churchRosser.mp d
  exact Bilateral.disjoint m (Membership.triple (Membership.identity (outer (data m))) 0 0)
    (Membership.triple (Membership.identity (outer (data m))) 0 0) t w (Jump.beta _ l) (Jump.beta _ r)

theorem ends (h : Red (run c t) v) :
    (∃ p q, v = p ·ₗ q ∧ Red t q) ∨ Red (inner c (Escapes.point c t)) v := by
  rcases Shorten.expose (.left .root) h with d | l
  · cases d with | app _ r => exact .inl ⟨_,_,rfl,r⟩
  rcases Shorten.expose (fire (finish c t)) l with d | l
  · cases d with | app _ r => exact .inl ⟨_,_,rfl,r⟩
  · exact .inr l

/-- Arbitrary tags, with no normality condition on either side. -/
theorem recover (m : Choices.Menu) {v : Closed}
    (l : Red (Escapes.point (data m) t) v) (r : Red (Escapes.point (data m) u) v) : Beta t u := by
  obtain ⟨_,p,q,h⟩ := FrontierResearch.Canonical.boxJoin l r
  rcases ends p with ⟨_,_,rfl,a⟩ | d
  · rcases ends q with ⟨_,_,e,k⟩ | k
    · cases e
      exact a.sound.trans k.sound.symm
    · obtain ⟨_,e,_⟩ := Shorten.binder k
      cases e
  · rcases ends q with ⟨_,_,rfl,_⟩ | k
    · obtain ⟨_,e,_⟩ := Shorten.binder d
      cases e
    obtain ⟨_,a,b,w⟩ := Payload.shorten (unlisted m t) d k
    exact recover m a b
termination_by nodes v
decreasing_by exact Nat.lt_trans w h

def send (c : Stages.Data) := lam (box (w (arm c ·ₗ arm c) ·ₗ var none))

theorem applySend (c : Stages.Data) (t : Closed) : Beta (send c ·ₗ t) (Escapes.point c t) := by
  apply Beta.root.trans
  rw [FrontierResearch.Canonical.subBox,sub,w,cancel]
  exact .refl

theorem negative (m : Choices.Menu) :
    let c := data m
    let C := outer c
    let D := send c
    (∀ Z, Fixed C (D ·ₗ Z)) ∧
    (∀ X Y, Beta (D ·ₗ X) (D ·ₗ Y) ↔ Beta X Y) ∧
    (∀ i Z, ¬ Beta (D ·ₗ Z) (candidate C i)) ∧
    ¬ Rigidity.Covers C C D := by
  intro c C D
  have misses : ∀ i Z, ¬ Beta (D ·ₗ Z) (candidate C i) :=
    fun i Z h => (Escapes.further m i).2.2 Z (h.symm.trans (applySend c Z))
  refine ⟨fun Z => Payload.fixedOfBeta (Escapes.fixed c Z) (applySend c Z).symm,?_,misses,?_⟩
  · intro X Y
    refine ⟨fun h => ?_,fun h => .app .refl h⟩
    obtain ⟨_,a,b⟩ := churchRosser.mp ((applySend c X).symm.trans (h.trans (applySend c Y)))
    exact recover m a b
  · intro h
    obtain ⟨_,_,e⟩ := h _ (fixedCandidate C 0)
    exact misses 0 _ e

/-- The same injection after projection is a counterexample to dropping
    coverage for the question about the unchanged image. -/
theorem moves (m : Choices.Menu) {G P Q : Closed}
    (u : Transfer.Maps (outer (data m)) G (fun a => P ·ₗ a) (fun a => Q ·ₗ a)) :
    let C := outer (data m)
    let H := Rigidity.compose (send (data m)) P
    (∀ X, Fixed G X → Fixed C (H ·ₗ X)) ∧
    (∀ X Y, Fixed G X → Fixed G Y → Beta (H ·ₗ X) (H ·ₗ Y) → Beta X Y) ∧
    (∀ i X, ¬ Beta (H ·ₗ X) (P ·ₗ candidate G i)) := by
  intro C H
  obtain ⟨f,g,_⟩ := negative m
  have k (X) := Rigidity.value (send (data m)) P X
  refine ⟨fun X _ => Payload.fixedOfBeta (f _) (k X).symm,?_,?_⟩
  · intro X Y x y h
    exact Transfer.reflects u x y ((g _ _).mp ((k X).symm.trans (h.trans (k Y))))
  · intro i X h
    exact Escapes.outside m u i _ (h.symm.trans ((k X).trans (applySend _ _)))

end FrontierResearch.DuplicationGroups.Controls
