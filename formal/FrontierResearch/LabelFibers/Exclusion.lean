import FrontierResearch.LabelFibers.Hybrid

/-! Two obstructions for the combined list, with a single arbitrary zero and arbitrary data. -/
namespace FrontierResearch.LabelFibers.Exclusion
open T Factor Slots Projection SwapLabels RawChange.Ground SuffixReturn.Rules
open TheoryReturn.Anchors TheoryReturn TheoryReturn.Edge Fiber Move Erase Catalog Hybrid
open OpenLabels.Wait (Zero)
open ZeroReturn.Probes (probe zeroArgs)
open LiteralReturn (op)
open Stages (Data)
open Plate (Guarded index)
open Contrasts (testSlot)

variable {c : Data} {f : Rule} {g : Frame} {X Y u v C U V : Closed} {p q : Pair} {i j : Nat}

def Off (x : Closed) := Plate.Avoids x ∧ ∀ i, ¬ Beta x (testSlot i)

theorem zeroOff (z : Zero X) : Off X := by
  constructor
  · intro n e
    obtain ⟨_,l,r⟩ := churchRosser.mp e
    cases Rigid.eq (normalRigid (BohmSeed.tagNormal n)) r
    exact z _ l
  · intro n e
    obtain ⟨_,l,r⟩ := churchRosser.mp e
    obtain ⟨_,_,_,_,s⟩ := (Shape.raw _ _).follow r
    exact PairedReturn.Read.clearNoLam (fun _ t => z _ (l.trans t)) s

theorem names (c : Data) (p : Pair) : Off (name (op c 0) p) := by
  have k := (LiteralReturn.labels c p.1 p.2).symm
  constructor
  · intro n e
    obtain ⟨_,l,r⟩ := churchRosser.mp (k.trans e)
    cases Rigid.eq (normalRigid (BohmSeed.tagNormal n)) r
    exact Wide.noNormal (p := p) l (BohmSeed.tagNormal n)
  · intro n e
    obtain ⟨_,l,r⟩ := churchRosser.mp (k.trans e)
    obtain ⟨_,_,_,_,s⟩ := (Shape.raw _ _).follow r
    exact PairedReturn.Trace.outClear l s

theorem source (a : Off g.a) (b : Off g.b) (c : Off g.c) (d : Off g.d) (s : Source g p) :
    Off p.1 ∧ Off p.2 := by
  cases s with
  | both x y => exact ⟨zeroOff x,zeroOff y⟩
  | left => exact ⟨a,b⟩
  | back => exact ⟨b,a⟩
  | right => exact ⟨c,d⟩
  | turn => exact ⟨d,c⟩

theorem plate (z : Zero X) (a : Off u) (b : Off v) (t : Coarse (Probe.frame X u v) p (index i)) :
    Beta (testSlot (i+1)) p.1 ∧ Beta (testSlot 0) p.2 := by
  have l := zeroOff (zeroArgs z).1
  have r := zeroOff (zeroArgs z).2.1
  have w : Guarded (Probe.frame X u v) := ⟨l.1,r.1,a.1,b.1⟩
  rcases t with h|⟨_,q,s,e⟩
  · exact Plate.isolated w (Fiber.sym (generated _) h)
  · exact ((source l r a b s).1.2 _ (Plate.isolated w e).1.symm).elim

theorem regular (z : Zero X) (a : Off u) (b : Off v) (d : i ≠ j)
    (t : Coarse (Probe.frame X u v) p (witness i,witness j)) : E p (witness i,witness j) := by
  have l := zeroOff (zeroArgs z).1
  have r := zeroOff (zeroArgs z).2.1
  rcases t with h|⟨_,q,s,e⟩
  · exact Fiber.single d (widen (inside _) h)
  · have w := source l r a b s
    rcases Fiber.single d (widen (inside _) (Fiber.sym (generated _) e)) with m|m|⟨_,k,_⟩
    · exact (w.1.1 _ m.1).elim
    · exact (d (witnessDistinct _ _ m.2)).elim
    · rcases k with k|k <;> exact (w.1.1 _ k.1).elim

variable (s : Tape c f) (e : Compatible f) (d : TotalSlots f) (m : Row f)
include s e d m

theorem onePlate (z : Zero X)
    (l : Proof (op c 0) (probe X) (Plate.data (op c 0) i) p (index i))
    (r : Proof (op c 0) (probe X) (Plate.data (op c 0) j) p (index j)) : i = j := by
  have one {i : Nat} (h : Proof (op c 0) (probe X) (Plate.data (op c 0) i) p (index i)) :=
    plate z (names c (index i)) (names c (index i).swap) (Hybrid.compare s e d m z h)
  exact Nat.succ.inj (Contrasts.apartSlots ((one l).1.trans (one r).1.symm))

theorem noHit (z : Zero X) : ¬ Hit (op c 0) (probe X) := by
  rintro ⟨p,l,r⟩
  have w := regular z (names c transposed) (names c transposed.swap) Nat.zero_ne_one
    (Hybrid.compare s e d m z (p := p) (q := transposed) r)
  have a := Hybrid.compare s e d m z (p := p) (q := diag) l
  have j := Hybrid.trans (Hybrid.sym a) (.inl (liftE (generated _) w))
  exact mismatch (regular z (names c diag) (names c diag.swap) Nat.zero_ne_one j)

theorem noReturn : ¬ Retracts (op c 0) U := by
  intro r
  obtain ⟨_,_,h⟩ := Projection.necessary r
  have z : Zero omegaTerm := by
    intro _ v
    cases omegaControl.2.1 _ v
  exact noHit s e d m z (TheoryReturn.Anchors.necessary h _)

end FrontierResearch.LabelFibers.Exclusion
