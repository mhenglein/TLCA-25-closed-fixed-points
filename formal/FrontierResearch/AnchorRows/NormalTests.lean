import FrontierResearch.AnchorRows.Markers

/-! Two concrete omitted blocks suffice, without search assumptions on the list. -/
namespace FrontierResearch.AnchorRows.NormalTests
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
open OpenLabels.Wait (slotZero)
open Pins Feedback Count Invariant Orbit Markers
open RawChange.Ground (Passive exactWitness)
open TheoryReturn.Wide (Basic frame)
local infixl:70 " ·ₗ " => T.app

variable {c : Stages.Data} {s : SetOfPairs} {g : Rule} {p q : Pair}
  {i j : Nat} {M N X : Closed}

def key (i : Nat) : Pair := (witness 0, witness i)
def hasKey (i : Nat) (p : Pair) := E (key i) p ∨ E (key i) p.swap

theorem carry (k : 1 < i) (x : hasKey i p) (a : Passive p.1 q.1) (b : Passive p.2 q.2) :
    hasKey i q := by
  rcases x with e|e
  · obtain ⟨l,r⟩ := LiteralReturn.singleton k e
    exact .inl (.inl ⟨(exactWitness (.chain (.flip a) (.base l.symm))).symm,
      (exactWitness (.chain (.flip b) (.base r.symm))).symm⟩)
  · obtain ⟨l,r⟩ := LiteralReturn.singleton k e
    exact .inr (.inl ⟨(exactWitness (.chain (.flip b) (.base l.symm))).symm,
      (exactWitness (.chain (.flip a) (.base r.symm))).symm⟩)

theorem keep {p q : Pair} (k : 1 < i) (e : Same Passive p q) : hasKey i p ↔ hasKey i q := by
  induction e with
  | base h =>
    exact ⟨Or.imp (fun x => transE x h) (fun x => transE x (pairRelReverse h)),
      Or.imp (fun x => transE x (flipE h)) (fun x => transE x (pairRelReverse (flipE h)))⟩
  | swap => exact ⟨Or.symm,Or.symm⟩
  | raw a b => exact ⟨fun x => carry k x a b,fun x => carry k x (.flip a) (.flip b)⟩
  | symm _ a => exact a.symm
  | trans _ _ a b => exact a.trans b

theorem rigid (k : 1 < i) (e : Same Passive (key i) (key j)) : i = j := by
  rcases (keep k e).mp (.inl (Pins.refl _)) with l|l
  · exact witnessDistinct _ _ (LiteralReturn.singleton k l).2
  · exact (witnessNe (i := i) (j := 0) (by omega) (LiteralReturn.singleton k l).2).elim

variable (d : Search c s) (h : Marked d) (sub : Table.Subrow g (rows d))
include h sub

theorem untouched (k : 1 < i) (a : ¬ s.mem (key i)) : ¬ Touched g Passive (key i) := by
  rintro ⟨X,t,u,e⟩
  have b := (keep k e).mp (.inl (Pins.refl _))
  rcases branch d (sub u) with ⟨y,_⟩ | ⟨l,v,_,r⟩
  · rcases b with z|z
    · exact a (s.sat (flipE z) y)
    · exact a (s.sat (flipE z) (s.rev y))
  obtain ⟨_,w,f,_⟩ := h.data v
  rcases b with z|z
  · have m := (LiteralReturn.singleton k (transE z r)).1
    exact noWitness (slotZero w _) _ (f.symm.trans m.symm)
  · have m := (LiteralReturn.singleton k (transE z (pairRelReverse r))).2
    exact noWitness (slotZero w _) _ (f.symm.trans m.symm)

variable (t : Table.Tape c g) (m : Marks c)
include t m

theorem direct (x : Basic M) (y : Basic N) (k : 1 < i) (l : 1 < j)
    (a : ¬ s.mem (key i)) (b : ¬ s.mem (key j))
    (h' : Answers c (key i) (key j) (enc M N)) : i = j := by
  obtain ⟨H,p,u,v,w⟩ := h'
  have o {r : Pair} (e : ¬ Touched g Passive r) : ¬ Touched g (TheoryReturn.Path.Eqn (frame c M N r)) r :=
    fun ⟨_,_,i,z⟩ => e ⟨_,_,i,broad z⟩
  exact rigid k ((seen t m x y (o (untouched d h sub k a)) u w).trans
    (seen t m x y (o (untouched d h sub l b)) v w).symm)

theorem noReturn (a : ¬ s.mem (key 2)) (b : ¬ s.mem (key 3)) : ¬ Retracts (C c) X := by
  intro e
  obtain ⟨_,_,u⟩ := Projection.necessary e
  have y : Basic ident := .inr rfl
  exact (by decide : 2 ≠ 3) (direct d h sub t m y y (by decide) (by decide) a b (underLaws u _ _ _))

omit h sub t m in
theorem anchorMiss (l : 1 < i) : ¬ anchors.mem (key i) := by
  rintro (k|k)
  · exact witnessNe (i := i) (j := 0) (by omega) (LiteralReturn.singleton l k).2
  · exact witnessNe (i := i) (j := 1) (by omega) (LiteralReturn.singleton l k).2

omit h sub t m in
theorem anchorsFail (b : Search c anchors) (z : Marked b) (w : Table.Subrow g (rows b))
    (r : Table.Tape c g) (n : Marks c) : ¬ Retracts (C c) X :=
  noReturn b z w r n (anchorMiss (by decide)) (anchorMiss (by decide))

end FrontierResearch.AnchorRows.NormalTests
