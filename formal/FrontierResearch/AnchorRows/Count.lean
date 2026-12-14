import FrontierResearch.AnchorRows.Feedback

/-! Fixed points on all inputs. No hypothesis of separation is used in the first count. -/
namespace FrontierResearch.AnchorRows.Count
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
open Pins Feedback
local infixl:70 " ·ₗ " => T.app

variable {c : Stages.Data} {s : SetOfPairs} {p q : Pair} {X Y : Closed} {g : Rule}
variable (d : Search c s)

def make : Closed := lam (lam (enc (var (some none)) (var none)))
def flipMake : Closed := lam (lam (enc (var none) (var (some none))))

theorem makeApp (u v : Closed) : Beta (make ·ₗ u ·ₗ v) (enc u v) := by
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [encSub,sub,up,plug,cancel]
  exact .refl
theorem flipApp (u v : Closed) : Beta (flipMake ·ₗ u ·ₗ v) (enc v u) := by
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [encSub,sub,up,plug,cancel]
  exact .refl

theorem reverseAll (c : Stages.Data) (X : Closed) :
    Beta (F c ·ₗ X) (enc (op c 4 ·ₗ X) (op c 3 ·ₗ X)) :=
  (afterApply _ _).trans ((Beta.app .refl (assembleApply _ _ _)).trans (swap _ _))

include d in
theorem returnIff (a : ∃ p, s.mem p) : Fixed (R c) X ↔ On c s X := by
  obtain ⟨_,k⟩ := a
  exact ⟨fun e => forcedOn d ⟨make,_,k,makeApp _ _,(makeApp _ _).trans
    ((assembleApply _ _ _).symm.trans e)⟩,keeps (supply d)⟩

include d in
theorem count (a : ∃ p, s.mem p ∧ E p p.swap) :
    Fixed (F c) X ↔ ∃ p, s.mem p ∧ Beta (Z c p.swap) (Z c p) ∧ Beta X (Z c p) := by
  obtain ⟨p,t,h⟩ := a
  constructor
  · intro k
    have m : target c flipMake p := (flipApp _ _).trans (move d.covers (flipE h))
    obtain ⟨q,u,e⟩ := forcedOn d ⟨_,_,t,m,(flipApp _ _).trans ((reverseAll c X).symm.trans k)⟩
    have z := (action (supply d) ⟨_,u,e⟩).trans (swapped e)
    exact ⟨q,u,z.symm.trans (k.trans e),e⟩
  · rintro ⟨p,u,b,e⟩
    exact (action (supply d) ⟨_,u,e⟩).trans ((swapped e).trans (b.trans e.symm))

def anchors : SetOfPairs where
  mem p := E p diag ∨ E p transposed
  sat h t := t.imp (transE (flipE h)) (transE (flipE h))
  rev t := t.imp (fun h => pairRelReverse h)
    (fun h => transE (pairRelReverse h) (flipE (pairRelSwapSelf (1 : Fin 2))))

theorem symmetric (h : anchors.mem p) : E p p.swap := by
  rcases h with e|e
  · exact transE e (flipE (pairRelReverse e))
  · exact transE e (transE (pairRelSwapSelf (1 : Fin 2)) (flipE (pairRelReverse e)))

theorem one (p : Pair) (h : E p p.swap) : ∃ a : SetOfPairs, ∀ q, a.mem q ↔ E q p :=
  ⟨⟨fun q => E q p,fun e t => transE (flipE e) t,
    fun e => transE (pairRelReverse e) (flipE h)⟩,fun _ => Iff.rfl⟩

theorem convertReal :
    Realizes 1 (C c) ↔ ∀ p q, Beta (lab c p) (lab c q) ↔ E p q := by
  constructor
  · intro a p q
    exact ⟨fun h => (a _ _ _ _).mp ((labels c _ _).trans (h.trans (labels c _ _).symm)),
      fun h => (labels c _ _).symm.trans (((a _ _ _ _).mpr h).trans (labels c _ _))⟩
  · intro a u v x y
    have z := a (u,v) (x,y)
    exact ⟨fun h => z.mp ((labels c _ _).symm.trans (h.trans (labels c _ _))),
      fun h => (labels c _ _).trans ((z.mpr h).trans (labels c _ _).symm)⟩

variable (t : Table.Tape c g) (j : Table.Subrow g (rows d))

include t j in
theorem iffPins :
    Realizes 1 (C c) ↔ ∀ p q, s.mem p → s.mem q → Beta (Z c p) (Z c q) → E p q := by
  rw [convertReal]
  refine ⟨fun a p q _ _ e => (a _ _).mp (recover e).1,?_⟩
  intro h p q
  rw [Table.kernel t (supply d) j]
  exact ⟨fun e => e.elim id (fun k => h _ _ k.1 k.2.1 k.2.2),Or.inl⟩

include t j in
theorem oneExact (h : ∀ p q, s.mem p → s.mem q → E p q) : Realizes 1 (C c) :=
  (iffPins d t j).mpr fun p q a b _ => h p q a b

include t j in
theorem labelsTurn (b : Beta (lab c p) (lab c q)) : Beta (lab c p.swap) (lab c q.swap) :=
  (Table.kernel t (supply d) j).mpr
    ((stable d.covers s).rev ((Table.kernel t (supply d) j).mp b))

include t j in
theorem firstIff (a : ∃ q, s.mem q) :
    Beta (op c 3 ·ₗ Z c p) (lab c p) ↔ s.mem p := by
  constructor
  · intro e
    obtain ⟨q,b⟩ := (supply d).total (Z c p)
    have z := both (gives d) b
    have w := labelsTurn d t j (p := q) (q := p) (z.1.symm.trans e)
    have k : Fixed (R c) (Z c p) := (assembleApply _ _ _).trans (encCongr e (z.2.trans w))
    obtain ⟨u,m,f⟩ := (returnIff d a).mp k
    rcases (Table.kernel t (supply d) j (p := p) (q := u)).mp (recover f).1 with x|x
    · exact s.sat (flipE x) m
    · exact x.1
  · intro m
    exact (both (gives d) ((supply d).pin m)).1

include t j in
theorem lawsIff (a : ∃ q, s.mem q) :
    Laws (C c) (op c 3) (op c 4) ↔ ∀ p, s.mem p := by
  constructor
  · intro h p
    exact (firstIff d t j a).mp ((Beta.app .refl (outs c _ _).symm).trans
      ((h.2 _ _).trans (labels c _ _)))
  · exact fun h => ⟨full (supply d),fun u v => (onPin (supply d) (h (u,v))).1⟩

end FrontierResearch.AnchorRows.Count
