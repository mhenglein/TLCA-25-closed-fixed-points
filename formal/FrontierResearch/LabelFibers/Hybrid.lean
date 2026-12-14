import FrontierResearch.LabelFibers.Plate

/-! Add one independent pair of maps reading both raw cells of every slot. Characterize what this row can identify in a principal theory. -/
namespace FrontierResearch.LabelFibers.Hybrid
open SwapLabels
open T Factor Slots RawChange.Ground RawChange.Patterns SuffixReturn.Rules TheoryReturn.Anchors
open Fiber Move TheoryReturn TheoryReturn.Edge TheoryReturn.Path Erase Catalog
open OpenLabels.Wait (Zero)
open ZeroReturn.Probes (probe)
open Injective (fst snd)
open Readback (K Palette)
open LiteralReturn (op Covers)
open Stages (Data)

variable {c : Data} {f : Rule} {g : Frame} {X Y a b u v : Closed} {p q t : Pair}

def Compatible (f : Rule) := ∀ {X Y p q}, f X p → f Y q → Beta X Y → E p q
def Row (f : Rule) := ∀ {X p}, f X p →
  (∃ a b, Beta X (enc a b) ∧ E p (a,b)) ∨ (Zero p.1 ∧ Zero p.2)

def same (g : Frame) := Beta (enc g.a g.b) (enc g.c g.d)

def plain (e : Compatible f) (d : same g) : Palette f g where
  eq := K g
  base h := h
  symm v := Fiber.sym (generated _) v
  trans a b := Fiber.join (generated _) (inside g) a b
  flip v := Fiber.rev (generated _) v
  row a b u := Fiber.liftE (generated _) (e a b (Equations.collapse d u))

theorem kernel (s : Tape c f) (w : Compatible f) (h : Covers c) :
    Realizes 1 (op c 0) := by
  have zero : Zero omegaTerm := by
    intro b e
    cases omegaControl.2.1 _ e
  let g := Probe.frame omegaTerm (fst omegaTerm) (snd omegaTerm)
  have d : same g := .refl
  intro a b x y
  refine ⟨fun u => ?_,fun t => (LiteralReturn.labels _ _ _).trans
    ((LiteralReturn.preserves h t).trans (LiteralReturn.labels _ _ _).symm)⟩
  have t := Readback.byPalette (plain w d) (Probe.guards s zero _ _)
    (p := (a,b)) (q := (x,y)) (.base u)
  exact betaKernel.mp (Fiber.widen (r := Eqn g) (fun l => Equations.collapse d l) t)

inductive Source (g : Frame) : Pair → Prop where
  | both {p : Pair} : Zero p.1 → Zero p.2 → Source g p
  | left : Source g (g.a,g.b)
  | back : Source g (g.b,g.a)
  | right : Source g (g.c,g.d)
  | turn : Source g (g.d,g.c)

def Pool (g : Frame) (p : Pair) := ∃ q, Source g q ∧ K g p q
def Coarse (g : Frame) (p q : Pair) := K g p q ∨ (Pool g p ∧ Pool g q)

theorem shift (h : K g p q) (t : Pool g q) : Pool g p := by
  obtain ⟨r,s,e⟩ := t
  exact ⟨r,s,Fiber.join (generated _) (inside g) h e⟩

theorem turned (t : Pool g p) : Pool g p.swap := by
  obtain ⟨r,s,e⟩ := t
  refine ⟨r.swap,?_,Fiber.rev (generated _) e⟩
  cases s with
  | both x y => exact .both y x
  | left => exact .back
  | back => exact .left
  | right => exact .turn
  | turn => exact .right

theorem sym (d : Coarse g p q) : Coarse g q p :=
  d.imp (Fiber.sym (generated _)) And.symm

theorem trans (l : Coarse g p q) (r : Coarse g q t) : Coarse g p t := by
  rcases l with l|l <;> rcases r with r|r
  · exact .inl (Fiber.join (generated _) (inside g) l r)
  · exact .inr ⟨shift l r.1,r.2⟩
  · exact .inr ⟨l.1,shift (Fiber.sym (generated _) r) l.2⟩
  · exact .inr ⟨l.1,r.2⟩

theorem reach {k : Nat} (l : Red a X) (r : Red b Y) (h : Boundary.Reach g k X Y) :
    Pool g (a,b) := by
  obtain ⟨i,_,_,_,_,_,x,y,v⟩ := h
  have e {a' b' u v : Closed} (w : Source g (a',b')) (p : Lit a' u) (q : Lit b' v)
      (m : Chain g i X u) (n : Chain g i Y v) : Pool g (a,b) :=
    ⟨_,w,.inl ⟨Exact.sound (k := i) ⟨_,_,l,p.red,m⟩,Exact.sound (k := i) ⟨_,_,r,q.red,n⟩⟩⟩
  rcases v with (d|d)|(d|d)
  · exact e .left d.1 d.2.1 x y
  · exact e .back d.2.1 d.1 x y
  · exact e .right d.2.2.1 d.2.2.2 x y
  · exact e .turn d.2.2.2 d.2.2.1 x y

theorem slotPair (h : Eqn g (enc a b) (enc u v)) : Coarse g (a,b) (u,v) := by
  obtain ⟨n,_,_,l,r,e⟩ := extension h
  obtain ⟨_,_,p,q,x⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,m,k,y⟩ := (Shape.raw _ _).follow r
  rcases Boundary.eitherEnd x y e with ⟨i,j⟩|⟨i,j⟩
  · exact .inl (.inl ⟨Exact.sound (k := n) ⟨_,_,p,m,i⟩,Exact.sound (k := n) ⟨_,_,q,k,j⟩⟩)
  · exact .inr ⟨reach p q i,reach m k j⟩

theorem remains (h : Eqn g (enc a b) X) : ∃ u v, Beta X (enc u v) := by
  obtain ⟨_,_,_,l,r,e⟩ := extension h
  obtain ⟨_,_,_,_,x⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,y⟩ := Catalog.resultShape e x
  exact ⟨_,_,r.sound.trans (SuffixReturn.Bridge.shapeBeta y)⟩

def TotalSlots (f : Rule) := ∀ x y, f (enc x y) (x,y)

theorem fromSlot (e : Compatible f) (d : TotalSlots f)
    (l : f X p) (r : f Y q) (h : Eqn g X Y) (s : Beta X (enc a b)) : Coarse g p q := by
  obtain ⟨u,v,t⟩ := remains (along (generated _) h s .refl)
  have i : K g p (a,b) := liftE (generated _) (e l (d _ _) s)
  have j : K g q (u,v) := liftE (generated _) (e r (d _ _) t)
  exact trans (.inl i) (trans (slotPair (along (generated _) h s t)) (sym (.inl j)))

theorem carries (e : Compatible f) (d : TotalSlots f) (m : Row f)
    (l : f X p) (r : f Y q) (h : Eqn g X Y) : Coarse g p q := by
  rcases m l with ⟨_,_,u,_⟩|v
  · exact fromSlot e d l r h u
  rcases m r with ⟨_,_,u,_⟩|w
  · exact sym (fromSlot e d r l (.flip h) u)
  · exact .inr ⟨⟨p,.both v.1 v.2,.inl ⟨.base .refl,.base .refl⟩⟩,
      ⟨q,.both w.1 w.2,.inl ⟨.base .refl,.base .refl⟩⟩⟩

def combined (e : Compatible f) (d : TotalSlots f) (m : Row f) (g : Frame) : Palette f g where
  eq := Coarse g
  base := .inl
  symm := sym
  trans := trans
  flip a := a.imp (Fiber.rev (generated _)) (fun t => ⟨turned t.1,turned t.2⟩)
  row := carries e d m

theorem compare (s : Tape c f) (e : Compatible f) (d : TotalSlots f) (m : Row f)
    (z : Zero X) (h : Proof (op c 0) (probe X) (enc u v) p q) :
    Coarse (Probe.frame X u v) p q :=
  Readback.byPalette (combined e d m _) (Probe.guards s z _ _) h

end FrontierResearch.LabelFibers.Hybrid
