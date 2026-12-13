import FrontierResearch.DuplicationGroups.Rows

/-! No padded solution projects to the canonical class of C022. All
    assumptions on the head computations are discharged here. -/
namespace FrontierResearch.DuplicationGroups.Membership
open T Stages Choices Recurrence Bohm BohmSeed
open FrontierResearch.Canonical (outer inner box data program tie subForm)
open Rows (Triple)
local infixl:70 " ·ₗ " => T.app
variable {r : Jump.Rule} {c : Stages.Data} {x y F P Q H X W : Closed} {b : Body}

def Good (c : Stages.Data) (X : Closed) :=
  (∃ k, X = entry c k ∨ X = twice c k) ∨ Unary.Call (outer c) X

theorem lists (c : Stages.Data) : Mixed.Lists c (Good c) :=
  ⟨fun k => .inl ⟨k,.inl rfl⟩, fun k => .inl ⟨k,.inr rfl⟩⟩

theorem notE (t : Triple r) (m : Menu) : ¬ Jump.Fits r (data m).e := by
  intro h
  obtain ⟨_,w⟩ := Rows.two t h (Stages.index (data m) 0)
  obtain ⟨_,_,p⟩ := FrontierResearch.Canonical.next (FrontierResearch.Canonical.leftChoice m 0)
  have v := p.trans (.step (FrontierResearch.Canonical.expose _ _) .refl)
  obtain ⟨_,e⟩ := Rows.mismatch (FrontierResearch.Canonical.through v w)
  cases e

theorem pick (t : Triple r) (m : Menu) {d : FrontierResearch.Data.D}
    (e : Beta x (FrontierResearch.Data.lit d)) :
    Rows.Block r ((data m).e ·ₗ x) (m.pick ·ₗ x ·ₗ outer (data m)) := by
  refine Rows.seq (Rows.along (Rows.start t (program m.pick (data m).s (data m).d (data m).t)) x) ?_
  unfold program
  apply Rows.Block.step (Rows.under (Rows.guarded (.inr (notE t m)) rfl) _)
  simp only [sub,w,BohmSeed.shift,up,plug,subForm,cancel]
  apply Rows.Block.step (Rows.guarded (.inr (Rows.noData t e)) rfl)
  simp only [sub,plug,cancel]
  exact .refl

theorem through (a : Rows.Block r x y) (p : Jump.Path r x (lam b)) :
    Jump.Path r y (lam b) := by
  induction a with
  | refl => exact p
  | step k _ ih =>
    cases p with
    | refl => cases k.ordinary
    | step j l =>
      cases k.unique j
      exact ih l

theorem fromIndex (t : Triple r) (m : Menu) {d : FrontierResearch.Data.D}
    (e : Beta x (FrontierResearch.Data.lit d)) (h : Jump.Many r ((data m).e ·ₗ x) (lam b)) :
    ∃ N, Good (data m) N ∧ Jump.Many r (box (inner (data m) N)) (lam b) := by
  obtain ⟨_,p,u⟩ := Jump.factor h
  cases u with
  | lam v =>
    have eq : sub (plug (outer (data m))) (Choices.call (m.pick ·ₗ x)) =
        m.pick ·ₗ x ·ₗ outer (data m) := by rw [Choices.call,sub,cancel]; rfl
    have g := Unary.ofLaw (Choices.transfer (Beta.app .refl e.symm) (m.all d))
    obtain ⟨_,a,k⟩ := Unary.exposePath (Normal.noNormal _) eq g
      (through (pick t m e) p) (.lam v)
    exact ⟨_,.inr a,k⟩

theorem exposes (t : Triple r) (m : Menu) : Exclusion.Exposes r (data m) (Good (data m)) := by
  intro M b g h
  rcases g with ⟨k,rfl | rfl⟩ | a
  · exact fromIndex t m (FrontierResearch.Canonical.numeral m k) h
  · exact fromIndex t m (constApply (FrontierResearch.Data.lit FrontierResearch.Data.D.z)
      (Stages.index (data m) k)) h
  · obtain ⟨_,l,u⟩ := Unary.expose (Normal.noNormal _) a h
    exact ⟨_,.inr l,u⟩

open AllPoints FiniteIterates Generator

theorem triple (iso : Transfer.Maps (outer c) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i k : Nat) : Triple (Exclusion.redirected iso i k) := by
  intro A
  exact ⟨_,rfl⟩

theorem outside (m : Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i : Nat) (g : Good (data m) X) : ¬ Beta (P ·ₗ candidate F i) X :=
  Exclusion.outside iso i 0 (Rows.actual (triple iso i 0) m) (lists _)
    (exposes (triple iso i 0) m) g

/-- Every index, with an arbitrary fixed point combinator. -/
theorem canonical (m : Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i : Nat) (h : Fpc H) : ¬ Beta (P ·ₗ candidate F i) (H ·ₗ outer (data m)) :=
  fun e => outside m iso i ((lists _).first 0) (e.trans (FrontierResearch.Canonical.same m h))

theorem lifted (m : Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i : Nat) : ¬ Beta (candidate F i) (Q ·ₗ entry (data m) 0) :=
  fun e => outside m iso i ((lists _).first 0)
    ((iso.pCongr e).trans (iso.left _ (FrontierResearch.Canonical.leftChoice m 0).fixed))

/-- Labels are numbered from 0 to n, inclusive. Already 0 is impossible. -/
theorem noGroups (m : Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (w : Beta W (Q ·ₗ entry (data m) 0)) (j : Nat → Nat) (n : Nat) :
    ¬ Width.Groups F ident j n W :=
  fun g => lifted m iso (j 0)
    (((Width.index g (Nat.zero_le n)).trans (identFixed _)).symm.trans w)

theorem identity (F : Closed) :
    Transfer.Maps F F (fun a => ident ·ₗ a) (fun a => ident ·ₗ a) := by
  have k : ∀ X, Fixed F X → Fixed F (ident ·ₗ X) :=
    fun X x => (Beta.app .refl (identFixed X)).trans (x.trans (identFixed X).symm)
  exact ⟨k,k,fun h => .app .refl h,fun h => .app .refl h,
    fun _ _ => (identFixed _).trans (identFixed _),fun _ _ => (identFixed _).trans (identFixed _)⟩

theorem direct (m : Menu) (i : Nat) (h : Fpc H) :
    ¬ Beta (candidate (outer (data m)) i) (H ·ₗ outer (data m)) :=
  fun e => canonical m (identity _) i h ((identFixed _).trans e)

/-- The menu premise is inhabited. The direct exclusion holds for the
    same function on which all canonical calls agree. -/
theorem exampleC022 :
    ∃ m : Menu, (∀ H, Fpc H → Beta (H ·ₗ outer (data m)) (entry (data m) 0)) ∧
      ∀ i, ¬ Beta (candidate (outer (data m)) i) (entry (data m) 0) := by
  obtain ⟨m⟩ := Choices.enumerate
  refine ⟨m,fun _ h => FrontierResearch.Canonical.same m h,?_⟩
  intro i h
  exact direct m i Choices.turing (h.trans (FrontierResearch.Canonical.same m Choices.turing).symm)

theorem unpack (Z : Closed) : Beta (Width.paint Z ·ₗ ident ·ₗ ident) Z := by
  apply (Beta.app (constApply _ _) .refl).trans
  apply Beta.trans Beta.root
  rw [sub,cancel]
  exact identFixed _

/-- A successful edit at a canonical call can fail the observation test.
    Probe the stored function on the constant function returning I. -/
theorem control (m : Menu) (i k : Nat) :
    let D := FrontierResearch.Canonical.escape (data m) k
    let B := Width.paint (const D)
    Beta (Tail.readSeed FixedDescent.CanonicalSeeds.program i B ·ₗ outer (data m)) D ∧
    ¬ Views.Agree (Width.token FixedDescent.CanonicalSeeds.step i) B := by
  intro D B
  refine ⟨(Canonical.strict m k i).1,?_⟩
  intro h
  have fixed := (FrontierResearch.Canonical.called (FixedDescent.CanonicalSeeds.isFpc i)
    (C := const ident) .refl).fixed
  have probe := fixed.symm.trans (constApply _ _)
  have a := Views.Agree.trans (.beta (Width.original _ _)) h
  have b := Views.apply (Views.apply a (.beta (.refl (m := ident)))) (.beta (.refl (m := ident)))
  have w := Views.Agree.trans (.beta (unpack _).symm) (b.trans (.beta (unpack _)))
  have z : Views.Agree D ident :=
    .trans (.beta (constApply D (const ident)).symm)
      ((Views.apply (Views.reverse w) (.beta .refl)).trans (.beta probe))
  exact Rows.noIdentity (Views.normal z rfl)

end FrontierResearch.DuplicationGroups.Membership
