import FrontierResearch.DuplicationGroups.Membership

/-! The projections also miss the escape family, including its extension
    by arbitrary closed tags. Only the unmodified side needs a normal tag. -/
namespace FrontierResearch.DuplicationGroups.Escapes
open T Stages Recurrence
open FrontierResearch.Canonical (outer inner box data dual dualOut escape escapeFixed)
open Rows (Triple)
local infixl:70 " ·ₗ " => T.app
variable {r : Jump.Rule} {c : Stages.Data} {t u Z F P Q : Closed} {k : Nat}

def arm (c : Stages.Data) := Head.loop (lam (dual c))
def run (c : Stages.Data) (t : Closed) := arm c ·ₗ arm c ·ₗ t
def point (c : Stages.Data) (t : Closed) := box (run c t)
def next (c : Stages.Data) := lam (sub (up (plug (arm c))) (sub Head.insert (lam (dual c))))

theorem finish (c : Stages.Data) (t : Closed) :
    sub (plug t) (sub (up (plug (arm c))) (sub Head.insert (lam (dual c)))) =
      inner c (point c t) := by
  rw [Head.compose]
  exact dualOut c (run c t)

theorem path (c : Stages.Data) (t : Closed) :
    WeakHead.Path (run c t) (inner c (point c t)) :=
  .step (.left .root) (.step (fire (finish c t)) .refl)

theorem fixed (c : Stages.Data) (t : Closed) : Fixed (outer c) (point c t) :=
  (FrontierResearch.Canonical.expose _ _).par.sound.trans
    (.lam (.app .refl (Factor.weaken (path c t).red.sound.symm some)))

theorem stop {b : Body} (h : Red (inner c t) (lam b)) : Views.Dark b := by
  rw [inner,outBody] at h
  obtain ⟨_,e,l⟩ := Shorten.binder h
  cases lam.inj e
  exact Views.darker (Exclusion.hidden _ _ _ _) l

theorem first (a : Triple r) (c : Stages.Data) (t : Closed) :
    Rows.Only r (run c t) (next c ·ₗ t) := by
  have no : ¬ Jump.Fits r (arm c) := by
    intro h
    obtain ⟨_,v⟩ := Rows.one a h (arm c) t
    exact (Views.current (stop (c := c) (t := point c t)
      (FrontierResearch.Canonical.through (path c t) v))).2 _ (.app .var)
  exact Rows.under (Rows.guarded (.inr no) rfl) _

theorem second (a : Triple r) (c : Stages.Data) (t : Closed) :
    Rows.Only r (next c ·ₗ t) (inner c (point c t)) := by
  have no : ¬ Jump.Fits r (next c) := by
    intro h
    obtain ⟨_,v⟩ := Rows.two a h t
    have w : WeakHead.Path (next c ·ₗ t) (inner c (point c t)) := .step (fire (finish c t)) .refl
    exact (Views.current (stop (c := c) (t := point c t)
      (FrontierResearch.Canonical.through w v))).1 _ rfl
  exact Rows.guarded (.inl no) (finish c t)

theorem pending (h : Jump.Below r (u ·ₗ t) Z) :
    ∃ x y, Z = x ·ₗ y ∧ Views.Agree t y := by
  cases h with | app _ v => exact ⟨_,_,rfl,Mixed.accord v⟩

theorem states (a : Triple r) (h : Jump.Many r (run c t) Z) :
    (∃ x y, Z = x ·ₗ y ∧ Views.Agree t y) ∨ Jump.Many r (inner c (point c t)) Z := by
  obtain ⟨_,p,z⟩ := Jump.factor h
  cases p with
  | refl => exact .inl (pending z)
  | step l p =>
    cases (first a c t).unique l
    cases p with
    | refl => exact .inl (pending z)
    | step w p =>
      cases (second a c t).unique w
      cases p with
      | refl => exact .inr (Mixed.below z)
      | step b => cases b

theorem both (a : Triple r) (n : ¬ Beta t (witness k))
    (l : Red (Shorten.state (dual c) k) Z) (s : Jump.Many r (run c t) Z) :
    Red (inner c (escape c k)) Z ∧ Jump.Many r (inner c (point c t)) Z := by
  rcases Shorten.casesState l with ⟨x,e⟩ | d <;>
    rcases states a s with ⟨y,v,h,g⟩ | b
  · cases (app.inj (h.symm.trans e)).2
    exact (n (Views.normal g (BohmSeed.tagNormal _))).elim
  · obtain ⟨_,f,_⟩ := Mixed.binder b
    cases e.symm.trans f
  · obtain ⟨_,f,_⟩ := Shorten.binder d
    cases h.symm.trans f
  · rw [dualOut] at d
    exact ⟨d,b⟩

theorem separate (m : Choices.Menu) (a : Triple r) (n : ¬ Beta t (witness k))
    {Z : Closed} (l : Red (escape (data m) k) Z) (s : Jump.Many r (point (data m) t) Z) :
    False := by
  let c := data m
  let ok := fun X => Membership.Good c X ∨ X = point c t
  have list : Mixed.Lists c ok :=
    ⟨fun i => .inl ((Membership.lists c).first i),fun i => .inl ((Membership.lists c).second i)⟩
  obtain ⟨_,u,v,h⟩ := Exclusion.boxes (X := Shorten.state (dual c) k) (Y := run c t) l s
  obtain ⟨p,q⟩ := both a n u v
  obtain ⟨_,_,g,b,d,w⟩ := Mixed.shorten (Rows.actual a m) list
    (Y := point c t) (.inr rfl) p q
  rcases g with good | rfl
  · exact Exclusion.disjoint (Rows.actual a m) (Membership.lists _) (Membership.exposes a m)
      good b d
  · exact separate m a n b d
termination_by nodes Z
decreasing_by exact Nat.lt_trans w h

open FiniteIterates
theorem outside (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i : Nat) (t : Closed) : ¬ Beta (P ·ₗ candidate F i) (point (data m) t) := by
  intro h
  have choose : ∃ k, ¬ Beta t (witness k) := by
    by_cases b : Beta t (witness 0)
    · exact ⟨1,fun e => Nat.zero_ne_one (witnessDistinct 0 1 (b.symm.trans e))⟩
    · exact ⟨0,b⟩
  obtain ⟨k,n⟩ := choose
  have z := escapeFixed (data m) k
  obtain ⟨_,l,s⟩ := Exclusion.comparison
    (Exclusion.observe iso (fixedCandidate F i) (iso.up _ z)) (iso.up _ z) h.symm (iso.left _ z)
  exact separate m (Membership.triple iso i k) n l s

theorem known (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i j : Nat) : ¬ Beta (P ·ₗ candidate F i) (escape (data m) j) :=
  outside m iso i (witness j)

/-- The direct padded sequence already supplies a fixed class beyond
    both previously displayed families, even allowing nonnormal tags. -/
theorem further (m : Choices.Menu) (i : Nat) :
    let C := outer (data m)
    let X := candidate C i
    Fixed C X ∧ (∀ H, Choices.Fpc H → ¬ Beta X (H ·ₗ C)) ∧
      ∀ t, ¬ Beta X (point (data m) t) :=
  ⟨fixedCandidate _ _,fun _ h => Membership.direct m i h,
    fun t e => outside m (Membership.identity _) i t ((identFixed _).trans e)⟩

end FrontierResearch.DuplicationGroups.Escapes
