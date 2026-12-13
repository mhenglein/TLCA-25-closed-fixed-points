import FrontierResearch.DuplicationGroups.Redirect

/-! A single padded value in the range suffices. Injectivity is used only
after the output alternative has been proved. -/
namespace FrontierResearch.DuplicationGroups.Injection
open T Stages FiniteIterates Families Directed.Budget
open FixedDescent.Live (advance padded simple)
open FrontierResearch.Canonical (outer data inner box expose)
local infixl:70 " ·ₗ " => T.app
variable {m : Choices.Menu} {X Y S P Q G K D C : Closed} {i j : Nat}

def ChoicesOf (Y T : Closed) (Z : Closed) := Z = Y ∨ Z = T

theorem link
    (iso : Transfer.Maps (outer (data m)) G (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (x : Fixed (outer (data m)) X) (y : Fixed (outer (data m)) Y)
    (hit : Beta (K ·ₗ X) (P ·ₗ candidate G i)) (out : Beta (K ·ₗ Y) S)
    (d : Fixed (outer (data m)) D) :
    Linked (data m) none (some (ChoicesOf Y (P ·ₗ candidate G i))) D S := by
  obtain ⟨_,_,_,l,r,p⟩ := Together.start K x y hit out
  have t := fixedCandidate G i
  have q := iso.up D d
  obtain ⟨_,e,b⟩ := simple (advance (padded G P i) (erase l)) q
  have a : Linked (data m) none (some (ChoicesOf Y (P ·ₗ candidate G i))) D
      (P ·ₗ candidate G i) := inputs (.inr rfl) d (iso.down _ t)
  have g := change (appLink (same Q) a) .refl (iso.right _ t).symm
  have h := Redirect.overlay (Exclusion.observe iso t q) (Or.inl rfl) g e p
  exact change h (b.trans (iso.left D d)).symm r.sound

/-- No injectivity or totality needed for this two-output test. -/
theorem select (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) G (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (x : Fixed (outer (data m)) X) (y : Fixed (outer (data m)) Y)
    (off : ¬ Beta Y (entry (data m) 0))
    (hit : Beta (K ·ₗ X) (P ·ₗ candidate G i)) (out : Beta (K ·ₗ Y) S)
    (s : Fixed (outer (data m)) S) : Beta S Y ∨ Beta S (P ·ₗ candidate G i) := by
  by_cases e : Beta S Y
  · exact .inl e
  right
  apply Classical.byContradiction
  intro f
  have u : Selection.Avoid m (ChoicesOf Y (P ·ₗ candidate G i)) S := by
    rintro _ (rfl|rfl)
    · exact ⟨y,off,fun w => e w.symm⟩
    · exact ⟨iso.down _ (fixedCandidate G i),
        Membership.outside m iso i ((Membership.lists _).first 0),fun w => f w.symm⟩
  have b : Beta S (box (inner (data m) S)) := s.symm.trans (expose _ _).par.sound
  obtain ⟨k,cost⟩ := compareIff.mp b
  exact Selection.exclude cost u (link iso x y hit out (Slow.fixed (data m) k))

def Into (C K : Closed) := ∀ Y, Fixed C Y → Fixed C (K ·ₗ Y)
def Reflects (C K : Closed) :=
  ∀ X Y, Fixed C X → Fixed C Y → Beta (K ·ₗ X) (K ·ₗ Y) → Beta X Y

/-- One noncanonical target, even with an unknown preimage. -/
theorem finish (f : Into C K) (inj : Reflects C K) (t : Fixed C D) {O : Closed}
    (ne : ¬ Beta D O)
    (choice : ∀ Y, Fixed C Y → ¬ Beta Y O → Beta (K ·ₗ Y) Y ∨ Beta (K ·ₗ Y) D) :
    ∀ Y, Fixed C Y → Beta (K ·ₗ Y) Y := by
  have keep := (choice D t ne).elim id id
  have away (Y) (y : Fixed C Y) (h : ¬ Beta Y O) : Beta (K ·ₗ Y) Y := by
    rcases choice Y y h with e|e
    · exact e
    exact e.trans (inj D Y t y (keep.trans e.symm))
  intro Y y
  by_cases h : Beta Y O
  · by_cases e : Beta (K ·ₗ Y) O
    · exact e.trans h.symm
    exact inj _ _ (f Y y) y (away _ (f Y y) e)
  exact away Y y h

theorem projected (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) G (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (f : Into (outer (data m)) K) (inj : Reflects (outer (data m)) K)
    (x : Fixed (outer (data m)) X) (hit : Beta (K ·ₗ X) (P ·ₗ candidate G i)) :
    ∀ Y, Fixed (outer (data m)) Y → Beta (K ·ₗ Y) Y :=
  finish f inj (iso.down _ (fixedCandidate G i))
    (Membership.outside m iso i ((Membership.lists _).first 0))
    (fun _ y off => select m iso x y off hit .refl (f _ y))

theorem direct (m : Choices.Menu)
    (f : Into (outer (data m)) K) (inj : Reflects (outer (data m)) K)
    (x : Fixed (outer (data m)) X) (hit : Beta (K ·ₗ X) (candidate (outer (data m)) i)) :
    ∀ Y, Fixed (outer (data m)) Y → Beta (K ·ₗ Y) Y :=
  projected m (Membership.identity _) f inj x (hit.trans (identFixed _).symm)

/-- The requested case, with all hypotheses expanded. -/
theorem noSplit (m : Choices.Menu) (K : Closed) (i j : Nat) :
    let C := outer (data m)
    (∀ Y, Fixed C Y → Fixed C (K ·ₗ Y)) →
    (∀ X Y, Fixed C X → Fixed C Y → Beta (K ·ₗ X) (K ·ₗ Y) → Beta X Y) →
    Beta (K ·ₗ candidate C i) (candidate C i) →
    Beta (K ·ₗ candidate C j) (candidate C j) := by
  intro C f inj hit
  exact direct m f inj (fixedCandidate C i) hit _ (fixedCandidate C j)

/-- All hypotheses of noSplit are simultaneously inhabited. -/
theorem identity (m : Choices.Menu) (i : Nat) :
    let C := outer (data m)
    Into C ident ∧ Reflects C ident ∧ Beta (ident ·ₗ candidate C i) (candidate C i) ∧
      ∀ j, Beta (ident ·ₗ candidate C j) (candidate C j) := by
  intro C
  have f : Into C ident := fun _ y => Payload.fixedOfBeta y (identFixed _).symm
  have h : Reflects C ident := fun _ _ _ _ e =>
    (identFixed _).symm.trans (e.trans (identFixed _))
  exact ⟨f,h,identFixed _,fun j => noSplit m ident i j f h (identFixed _)⟩

/-- Dropping reflection permits exactly the split in the question. -/
theorem constant (m : Choices.Menu) (i j : Nat) (ne : i ≠ j) :
    let C := outer (data m)
    let H := const (candidate C i)
    Into C H ∧ ¬ Reflects C H ∧ Beta (H ·ₗ candidate C i) (candidate C i) ∧
      ¬ Beta (H ·ₗ candidate C j) (candidate C j) := by
  intro C H
  have f : Into C H := fun _ _ => Payload.fixedOfBeta (fixedCandidate C i) (constApply _ _).symm
  have e : ¬ Beta (H ·ₗ candidate C j) (candidate C j) :=
    fun d => ne ((Distinct.direct m i j).mp ((constApply _ _).symm.trans d))
  exact ⟨f,fun h => e (noSplit m H i j f h (constApply _ _)),constApply _ _,e⟩

/-- A genuine injection in the other case. It misses the whole family. -/
theorem proper (m : Choices.Menu) :
    let C := outer (data m)
    let H := Controls.send (data m)
    Into C H ∧ Reflects C H ∧ ∀ i X, ¬ Beta (H ·ₗ X) (candidate C i) := by
  obtain ⟨f,h,e,_⟩ := Controls.negative m
  exact ⟨fun X _ => f X,fun X Y _ _ => (h X Y).mp,e⟩

end FrontierResearch.DuplicationGroups.Injection
