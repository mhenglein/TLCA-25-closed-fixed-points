import FrontierResearch.LabelFibers.Catalog

/-! Recover the full kernel relative to one equation, including repeated uses at an arbitrary second input. -/
namespace FrontierResearch.LabelFibers.Readback
open RawChange.Patterns
open T Factor Slots SwapLabels RawChange.Ground SuffixReturn.Rules TheoryReturn.Anchors
open TheoryReturn TheoryReturn.Edge TheoryReturn.Path Erase Fiber Catalog
open LiteralReturn Stages Recurrence
open TheoryReturn.Wide (cell)

variable {c : Data} {g : Frame} {p q : Pair} {X Y P Q U V : Closed} {n k : Nat}

abbrev K (g : Frame) := Fiber (Eqn g)

structure Palette (f : Rule) (g : Frame) where
  eq : Pair → Pair → Prop
  base : ∀ {p q}, K g p q → eq p q
  symm : ∀ {p q}, eq p q → eq q p
  trans : ∀ {p q r}, eq p q → eq q r → eq p r
  flip : ∀ {p q}, eq p q → eq p.swap q.swap
  row : ∀ {X Y p q}, f X p → f Y q → Eqn g X Y → eq p q

variable {f : Rule}
def Prior (z : Palette f g) (c : Data) (n : Nat) :=
  ∀ {j}, j < n → ∀ {p q : Pair}, Meet g j (cell c p) (cell c q) → z.eq p q

def Small (z : Palette f g) (c : Data) (n k : Nat) :=
  ∀ {p q : Pair}, Stops.Below g n (cell c p) (cell c q) k → z.eq p q

variable {z : Palette f g}

theorem atCell (a : Front c p X) (b : Front c q Y) (v : Eqn g X Y)
    (recursive : ∀ {p q}, X = cell c p → Y = cell c q → z.eq p q) : z.eq p q := by
  cases a <;> cases b
  · exact recursive rfl rfl
  · exact (disjoint (by assumption) v).elim
  · exact (disjoint (by assumption) (.flip v)).elim
  · exact z.base (decoded v)

theorem readFront {s : Tape c f} (w : Guard s g) (earlier : Prior z c n) (ih : Small z c n k)
    (a : Front c p X) (b : Front c q Y)
    (h : Stops.Below g n (enc X U) (enc Y V) k) : z.eq p q := by
  obtain ⟨_,_,l,r,t,u⟩ := h
  obtain ⟨_,_,i,_,shape⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,j,_,m⟩ := (Shape.raw _ _).follow r
  rcases Erase.front w.1 (awayAt (w.2.2 a) i.sound) (awayAt (w.2.2 b) j.sound) shape m t
    with direct|⟨y,lt,f⟩
  · apply atCell a b (Exact.sound (k := n) ⟨_,_,i,j,direct⟩)
    rintro x y rfl rfl
    exact ih ⟨_,_,i,j,direct,Nat.lt_trans (TwoClasses.Return.shapeSize shape).1 u⟩
  · have v := f.change i.sound.symm j.sound.symm
    apply atCell a b (Exact.sound v)
    rintro x y rfl rfl
    exact earlier lt v

theorem exposed {s : Tape c f} (w : Guard s g) (earlier : Prior z c n)
    (l : Stop c f p P) (r : Stop c f q Q) (t : Chain g n P Q) (ih : Small z c n (nodes P)) :
    z.eq p q := by
  cases l <;> rename_i a <;> cases r <;> rename_i b <;>
    obtain ⟨e,d⟩ := Stops.tagBelow a b t <;> try contradiction
  · obtain ⟨_,_,l,r,i,_⟩ := d
    obtain ⟨u,v⟩ := Read.boxMeet (g := g) (k := n) ⟨_,_,l,r,i⟩
    exact z.base (.inl ⟨Exact.sound u,Exact.sound v⟩)
  · exact readFront w earlier ih (by assumption) (by assumption) d
  · exact z.flip (p := p.swap) (q := q.swap)
      (readFront w earlier ih (by assumption) (by assumption) d)
  · obtain ⟨_,_,l,r,e,_⟩ := d
    exact z.row (by assumption) (by assumption) (Exact.sound (k := n) ⟨_,_,l,r,e⟩)
  · obtain ⟨_,_,l,r,e,_⟩ := d
    exact z.flip (p := p.swap) (q := q.swap)
      (z.row (by assumption) (by assumption) (Exact.sound (k := n) ⟨_,_,l,r,e⟩))

theorem step {s : Tape c f} (w : Guard s g) (earlier : Prior z c n) (ih : Small z c n k)
    (a : s.dom X) (b : s.dom Y) (l : Red X P) (r : Red Y Q)
    (t : Chain g n P Q) (lt : nodes P < k) : z.eq (s.pair X) (s.pair Y) := by
  rcases s.stops a l with ⟨_,_,_,rfl,rfl,i⟩ | i <;>
    rcases s.stops b r with ⟨_,_,_,rfl,rfl,j⟩ | j
  · cases markers w i j t
    exact z.base (.inl ⟨.base .refl,.base .refl⟩)
  · exact (Catalog.clear j t.symm).elim
  · exact (Catalog.clear i t).elim
  · apply exposed w earlier i j t
    rintro _ _ ⟨_,_,u,v,e,h⟩
    exact ih ⟨_,_,u,v,e,Nat.lt_trans h lt⟩

noncomputable def score (z : Palette f g) (a p : Pair) := Links.mark (z.eq a p)

theorem respect (v : z.eq p q) (a : Pair) : score z a p = score z a q :=
  congrArg Links.mark (propext ⟨fun u => z.trans u v,
    fun u => z.trans u (z.symm v)⟩)

noncomputable def weights {s : Tape c f} (w : Guard s g) (early : Prior z c n)
    (ih : Small z c n k) (a : Pair) : Links.Weights c where
  limit := k
  ok := s.dom
  val X := score z a (s.pair X)
  first := s.first
  second := s.second
  pair i := (respect (z.base (Fiber.liftE (generated _) (s.link i))) a).symm
  agree x y l r lt := respect (step w early ih x y l r (.refl _ _) lt) a

theorem atLength {s : Tape c f} (w : Guard s g) (early : Prior z c n) {p q : Pair} {P Q : Closed}
    (l : Red (cell c p) P) (r : Red (cell c q) Q) (t : Chain g n P Q) : z.eq p q := by
  have ih : Small z c n (nodes P) := by
    rintro i j ⟨_,_,u,v,e,k⟩
    exact atLength w early u v e
  have ok : Weight.Compatible (g,n) (weights w early ih p) :=
    fun a b i j e k => respect (step w early ih a b i j e k) p
  have result := Weight.read ok (s.data _ _) (s.data _ _) l r t (Nat.le_refl _)
  change score z p (s.pair (raw p.1 p.2)) = score z p (s.pair (raw q.1 q.2)) at result
  rw [s.atData,s.atData] at result
  have d : z.eq p p := z.base (.inl ⟨.base .refl,.base .refl⟩)
  by_cases h : z.eq p q
  · exact h
  · simp [score,Links.mark,d,h] at result
termination_by nodes P

theorem descend {s : Tape c f} (w : Guard s g)
    (h : Meet g n (cell c p) (cell c q)) : z.eq p q := by
  induction n using Nat.strongRecOn generalizing p q with
  | ind n ih =>
    obtain ⟨_,_,l,r,t⟩ := h
    exact atLength w (fun {j} a {u v} h => ih j a h) l r t

theorem byPalette (z : Palette f g) {s : Tape c f} (w : Guard s g)
    (e : Eqn g (name (op c 0) p) (name (op c 0) q)) : z.eq p q := by
  obtain ⟨_,h⟩ := extension e
  exact descend w (h.change (LiteralReturn.labels _ _ _) (LiteralReturn.labels _ _ _))

def emptyPalette (g : Frame) : Palette absent g where
  eq := K g
  base e := e
  symm e := Fiber.sym (generated _) e
  trans a b := Fiber.join (generated _) (inside g) a b
  flip e := Fiber.rev (generated _) e
  row a := False.elim a

theorem reflection {s : Schedule c} (w : Guard s g)
    (e : Eqn g (name (op c 0) p) (name (op c 0) q)) : K g p q :=
  byPalette (emptyPalette g) w e

theorem guardBoth {s : Schedule c} (w : Guard s g) (cover : Covers c) :
    Eqn g (name (op c 0) p) (name (op c 0) q) ↔ K g p q := by
  refine ⟨reflection w,fun h => ?_⟩
  have e {a b : Pair} (t : E a b) : Eqn g (name (op c 0) a) (name (op c 0) b) :=
    .base ((LiteralReturn.labels _ _ _).trans ((preserves cover t).trans (LiteralReturn.labels _ _ _).symm))
  rcases h with u|u|u
  · exact RawChange.Ground.labels (generated _) u.1 u.2
  · exact .chain (RawChange.Ground.labels (generated _) u.1 (.base .refl))
      (.chain (e (a := (p.2,p.2)) (b := (q.2,q.2)) (.inr (.inl ⟨.refl,.refl⟩)))
        (.flip (RawChange.Ground.labels (generated _) u.2 (.base .refl))))
  · exact e (betaKernel.mp (.inr (.inr
      ⟨restore (inside g) (p := p) u.1,restore (inside g) (p := q) u.2⟩)))

theorem exactKernel (s : Schedule c) (cover : Covers c) (w : ∀ a, Two (s.marker a)) :
    Realizes 1 (op c 0) := by
  let g := test 0 1 (witness 0) (witness 1)
  have h : Guard s g := guard w Nat.zero_ne_one _ _
  intro a b x y
  refine ⟨fun e => ?_,fun e => (LiteralReturn.labels _ _ _).trans ((preserves cover e).trans (LiteralReturn.labels _ _ _).symm)⟩
  apply betaKernel.mp
  have t := reflection h (p := (a,b)) (q := (x,y)) (.base e)
  exact Fiber.widen (r := Eqn g) (fun z => Equations.collapse .refl z) t

theorem variesAt {s : Schedule c} (w : Guard s g) (cover : Covers c) (t : ∀ a, Two (s.marker a)) :
    Move.Span (Move.Joint (op c 0) (enc g.a g.b) (enc g.c g.d)) p q ↔ K g p q :=
  Move.sharp (exactKernel s cover t) (inside g) (fun h => reflection w h)

end FrontierResearch.LabelFibers.Readback
