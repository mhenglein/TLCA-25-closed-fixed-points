import FrontierResearch.LabelFibers.FixedInputs
import FrontierResearch.OpenLabels.Retention

/-! An infinite family in the diagonal Passive fiber has singleton fibers for equations between slots whose entries avoid the witnesses. -/
namespace FrontierResearch.LabelFibers.Plate
open Factor
open T Slots SwapLabels Projection RawChange.Ground SuffixReturn.Rules TheoryReturn.Anchors
open Fiber Move TheoryReturn TheoryReturn.Edge TheoryReturn.Path Erase Catalog Contrasts
open OpenLabels.Wait (Zero)
open ZeroReturn.Probes (probe zeroArgs)
open Equations (Extend)

def Avoids (X : Closed) := ∀ i, ¬ Beta X (witness i)
def Guarded (g : Frame) := Avoids g.a ∧ Avoids g.b ∧ Avoids g.c ∧ Avoids g.d
def index (i : Nat) : Pair := (testSlot (i+1),testSlot 0)
abbrev PairFrame (C : Closed) (p q : Pair) : Frame := ⟨name C p,name C p.swap,name C q,name C q.swap⟩

variable {g : Frame} {X Y C M U V : Closed} {n i j : Nat} {p q : Pair}

theorem rawAll (i j : Nat) : Fiber Passive (index i) (index j) :=
  .inr (.inl ⟨allSlots _ _ _ _,allSlots _ _ _ _⟩)

theorem misses (w : Guarded g) {x y z : Closed} (e : Slot g (witness i) x y z) : False := by
  rcases e with (e|e)|(e|e)
  · exact w.1 _ e.1.red.sound
  · exact w.2.1 _ e.2.1.red.sound
  · exact w.2.2.1 _ e.2.2.1.red.sound
  · exact w.2.2.2 _ e.2.2.2.red.sound

theorem read (w : Guarded g) (l : Shape (witness i) (witness j) X) (e : Chain g n X Y) :
    Shape (witness i) (witness j) Y := by
  induction e with
  | nil => exact l
  | cons t _ ih =>
    obtain ⟨_,_,s,h|h⟩ := Transport.carry l t
    · cases h.1.same (BohmSeed.tagNormal i)
      cases h.2.same (BohmSeed.tagNormal j)
      exact ih s
    · exact (misses w h).elim

theorem exactSlot (w : Guarded g) (e : Eqn g (testSlot i) Y) : Beta Y (testSlot i) := by
  obtain ⟨_,_,_,l,r,t⟩ := extension e
  obtain ⟨_,_,u,v,h⟩ := (Shape.raw _ _).follow l
  cases Rigid.eq (normalRigid (BohmSeed.tagNormal i)) u
  cases Rigid.eq (normalRigid (by rfl)) v
  exact r.sound.trans (SuffixReturn.Bridge.shapeBeta (read (j := 0) w h t))

theorem isolated (w : Guarded g) (e : Fiber (Eqn g) (index i) p) :
    Beta (testSlot (i+1)) p.1 ∧ Beta (testSlot 0) p.2 := by
  rcases e with u|u|u
  · exact ⟨(exactSlot w u.1).symm,(exactSlot w u.2).symm⟩
  · exact (Nat.succ_ne_zero i (apartSlots (exactSlot w u.1).symm)).elim
  · have z := restore (inside g) (p := index i) u.1
    rcases z with z|z <;> exact (testNotNormal _ _ z.1).elim

theorem strict (w : Guarded g) (e : Fiber (Eqn g) (index i) (index j)) : i = j :=
  Nat.succ.inj (apartSlots (isolated w e).1)

theorem separate (e : E (index i) (index j)) : i = j := by
  have t : Guarded (⟨testSlot 0,testSlot 0,testSlot 0,testSlot 0⟩ : Frame) :=
    ⟨testNotNormal _,testNotNormal _,testNotNormal _,testNotNormal _⟩
  exact strict t (liftE (generated _) e)

theorem protects (k : Realizes 1 C) (d : ∀ a b, OpenLabels.Retention.Returns M C a b)
    (p q : Pair) : Guarded (PairFrame C p q) := by
  have l (a b : Closed) : Avoids (label C a b) :=
    fun _ t => OpenLabels.Retention.noNormal k d t (BohmSeed.tagNormal _)
  exact ⟨l _ _,l _ _,l _ _,l _ _⟩

theorem actual (h : Realizes 1 C) (d : Laws C U V) (i j : Nat) :
    Joint C (TheoryReturn.Anchors.point C (index i)) (TheoryReturn.Anchors.point C (index j))
      (index i) (index j) ∧
    (Fiber (Eqn (PairFrame C (index i) (index j))) (index i) (index j) → i = j) ∧
    Fiber Passive (index i) (index j) :=
  ⟨Global.forces h d _ _,strict (protects h (M := U) d.2 _ _),rawAll i j⟩

theorem ray (k : Realizes 1 C) (d : ∀ a b, OpenLabels.Retention.Returns M C a b)
    (z : Zero X) (i : Nat) :
    Guarded (Probe.frame X (name C (index i)) (name C (index i).swap)) := by
  have avoids {Y : Closed} (u : Zero Y) : Avoids Y := by
    intro j v
    obtain ⟨_,l,r⟩ := churchRosser.mp v
    cases Rigid.eq (normalRigid (BohmSeed.tagNormal j)) r
    exact u _ l
  have s := protects k d (index i) (index i)
  exact ⟨avoids (zeroArgs z).1,avoids (zeroArgs z).2.1,s.1,s.2.1⟩

abbrev data (C : Closed) (i : Nat) := TheoryReturn.Anchors.point C (index i)

theorem oneRaw (k : Realizes 1 C) (d : ∀ a b, OpenLabels.Retention.Returns M C a b)
    (z : Zero X) (l : Fiber (Extend (probe X) (data C i)) p (index i))
    (r : Fiber (Extend (probe X) (data C j)) p (index j)) : i = j := by
  have f := isolated (ray k d z i) (p := p) (Fiber.sym (generated _) l)
  have t := isolated (ray k d z j) (p := p) (Fiber.sym (generated _) r)
  exact Nat.succ.inj (apartSlots (f.1.trans t.1.symm))

theorem allHits (h : Realizes 1 C) (d : Laws C U V) (z : Zero X) :
    ∃ p, BothAt C U V (probe X) p ∧
    (∀ i, Proof C (probe X) (data C i) p (index i)) ∧
    ∀ i j, Fiber (Extend (probe X) (data C i)) p (index i) →
      Fiber (Extend (probe X) (data C j)) p (index j) → i = j := by
  obtain ⟨a,b,t,u⟩ := d.1 (probe X)
  exact ⟨(a,b),⟨t,u⟩,fun i => oneProof t (d.2 _ _),fun _ _ => oneRaw h (M := U) d.2 z⟩

theorem loss {c : Stages.Data} (s : Schedule c) (k : Realizes 1 (LiteralReturn.op c 0))
    (g : LiteralReturn.Covers c) (z : Zero X)
    (l : Proof (LiteralReturn.op c 0) (probe X) (data (LiteralReturn.op c 0) i) p (index i))
    (r : Proof (LiteralReturn.op c 0) (probe X) (data (LiteralReturn.op c 0) j) p (index j)) :
    i = j :=
  oneRaw (p := p) k (M := LiteralReturn.op c 1) (fun a b => (LiteralReturn.dataEquations g a b).1)
    z (i := i) (j := j) (Probe.reads s z _ _ l) (Probe.reads s z _ _ r)

theorem atOthers {c : Stages.Data} (s : Schedule c) {a b u v : Closed}
    (w : Guarded ⟨a,b,u,v⟩) (t : FixedInputs.Fits (LiteralReturn.op c 0)
      (enc a b) (enc u v) (index i) p) :
    Beta (testSlot (i+1)) p.1 ∧ Beta (testSlot 0) p.2 := by
  obtain ⟨_,m⟩ := ZeroReturn.Sequence.sequence
  exact isolated w (FixedInputs.bound m (FixedInputs.common s m _ _ _ _) t)

theorem counter (d : Full C U V) (r : rawAtSlots C U V) (i j : Nat) :
    Joint C (enc (index i).1 (index i).2) (enc (index j).1 (index j).2) (index i) (index j) ∧
    Guarded ⟨(index i).1,(index i).2,(index j).1,(index j).2⟩ :=
  ⟨universal d r _ _,testNotNormal _,testNotNormal _,testNotNormal _,testNotNormal _⟩

end FrontierResearch.LabelFibers.Plate
