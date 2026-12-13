import FrontierResearch.LiteralReturn.Dispatch

/-! Test an old relation on any finite list of new data.
    Soundness of a whole group of requests only uses positive links.
    The new kernel is not an assumption of this argument. -/
namespace FrontierResearch.SuffixReturn.Rules
open T LiteralReturn Stages Slots SwapLabels Projection
local infixl:70 " ·ₗ " => T.app
abbrev Pair := Closed × Closed
abbrev E (p q : Pair) := PairRel 1 p.1 p.2 q.1 q.2
def datum (c : Data) (p : Pair) := out (op c 0) p.1 p.2
def side (b : Bool) (p : Pair) := if b then p.swap else p

structure Family where
  graph : Nat → Closed → Pair → Prop
  agrees : ∀ {j X Y p q}, graph j X p → graph j Y q → Beta X Y → E p q

variable {c : Data} {f : Family} {p q : Pair} {j k : Nat} {X Y H : Closed}

theorem sideE (b : Bool) (a : E p q) : E (side b p) (side b q) := by
  cases b
  · exact a
  · exact pairRelReverse a

def Accept (f : Family) (j : Nat) (b : Bool) (X : Closed) (p : Pair) :=
  ∃ q, f.graph j X q ∧ E (side b q) p

theorem consistent {b : Bool} (r : Accept f j b X p) (s : Accept f j b Y q)
    (t : Beta X Y) : E p q := by
  obtain ⟨_,u,v⟩ := r
  obtain ⟨_,w,z⟩ := s
  exact transE (flipE v) (transE (sideE b (f.agrees u w t)) z)

def feed : {n : Nat} → Closed → (Fin n → Closed) → Closed
  | 0, h, _ => h
  | _ + 1, h, a => feed (h ·ₗ a 0) (fun i => a i.succ)

theorem feedBeta {a d : Fin k → Closed} (e : ∀ i, Beta (a i) (d i))
    (g : Beta X Y) : Beta (feed X a) (feed Y d) := by
  induction k generalizing X Y with
  | zero => exact g
  | succ k ih => exact ih (fun i => e i.succ) (.app g (e 0))

structure System (k : Nat) where
  row : Fin k → Nat
  rev : Fin k → Bool
  read : Fin k → Closed

def Fits (c : Data) (f : Family) (s : System k) (a : Fin k → Pair) :=
  ∀ i, Accept f (s.row i) (s.rev i) (feed (s.read i) (fun l => datum c (a l))) (a i)

def Couple (c : Data) (p q : Pair) :=
  Link c (raw p.1 p.2) (raw q.1 q.2) ∧ Link c (raw p.2 p.1) (raw q.2 q.1)

def Requests (c : Data) (f : Family) :=
  ∀ {k} {s : System k} {a d : Fin k → Pair},
    Fits c f s a → Fits c f s d → ∀ i, Couple c (a i) (d i)

theorem together (a : Couple c p q) : Beta (datum c p) (datum c q) :=
  (outs c _ _).trans ((encCongr (linked a.1) (linked a.2)).trans (outs c _ _).symm)

theorem safe (h : Requests c f) {s : System k} {a d : Fin k → Pair}
    (r : Fits c f s a) (t : Fits c f s d) (i : Fin k) : E (a i) (d i) :=
  consistent (r i) (t i) (feedBeta (fun l => together (h r t l)) .refl)

def mixed (c : Data) (p q : Pair) :=
  enc (label (op c 0) p.1 p.2) (label (op c 0) q.2 q.1)

/-- A finite calculation on terms with two extra equalities. The raw
    pair relation below is a separate relation, without a context rule. -/
inductive Change (c : Data) (p q : Pair) : {A : Type} → T A → T A → Prop where
  | beta {A : Type} {X Y : T A} : Beta X Y → Change c p q X Y
  | left {A : Type} : Change c p q (Bohm.closedIn (mixed c p q) : T A) (Bohm.closedIn (datum c p))
  | right {A : Type} : Change c p q (Bohm.closedIn (mixed c p q) : T A) (Bohm.closedIn (datum c q))
  | abs {A : Type} {X Y : T (Option A)} : Change c p q X Y → Change c p q (lam X) (lam Y)
  | symm {A : Type} {X Y : T A} : Change c p q X Y → Change c p q Y X
  | trans {A : Type} {X Y Z : T A} : Change c p q X Y → Change c p q Y Z → Change c p q X Z
  | app {A : Type} {X Y M N : T A} : Change c p q X Y → Change c p q M N → Change c p q (X ·ₗ M) (Y ·ₗ N)

inductive Walk (c : Data) (f : Family) (p q : Pair) : Pair → Pair → Prop where
  | rel {a d} : E a d → Walk c f p q a d
  | components {a d : Pair} : Change c p q a.1 d.1 → Change c p q a.2 d.2 → Walk c f p q a d
  | row {a d : Pair} {j : Nat} {b : Bool} {X Y : Closed} : Accept f j b X a → Accept f j b Y d → Change c p q X Y →
      Walk c f p q a d
  | symm {a d} : Walk c f p q a d → Walk c f p q d a
  | trans {a d w} : Walk c f p q a d → Walk c f p q d w → Walk c f p q a w

def Close (c : Data) (f : Family) := ∀ {p q}, Walk c f p q p q → Couple c p q

theorem changeBeta {A : Type} {X Y : T A} (h : Couple c p q) (r : Change c p q X Y) : Beta X Y := by
  obtain ⟨l,t⟩ := recover (together h)
  induction r with
  | beta e => exact e
  | left => exact Factor.weaken (show Beta (mixed c p q) (datum c p) from encCongr .refl t.symm) _
  | right => exact Factor.weaken (show Beta (mixed c p q) (datum c q) from encCongr l .refl) _
  | abs _ i => exact .lam i
  | symm _ i => exact i.symm
  | trans _ _ i u => exact i.trans u
  | app _ _ i u => exact .app i u

theorem collapse (h : Couple c p q) {a d} (r : Walk c f p q a d) : E a d := by
  induction r with
  | rel e => exact e
  | components l t => exact .inl ⟨changeBeta h l,changeBeta h t⟩
  | row l t g => exact consistent l t (changeBeta h g)
  | symm _ i => exact flipE i
  | trans _ _ i u => exact transE i u

theorem walkE (h : Close c f) (r : Walk c f p q p q) : E p q :=
  collapse (h r) r

theorem mixedOutside {C : Closed} (h : Realizes 1 C) (ne : ¬ E p q) :
    ¬ InRange C (enc (label C p.1 p.2) (label C q.2 q.1)) := by
  intro k
  obtain ⟨x,y,t⟩ := rangeIff.mp k
  obtain ⟨l,r⟩ := recover t
  exact ne (transE ((h _ _ _ _).mp l) (flipE (pairRelReverse ((h _ _ _ _).mp r))))

/-- This describes the extra pairs which can occur in the list,
    including either orientation of the two coordinates. -/
def Admitted (c : Data) (f : Family) (p q : Pair) :=
  E p q ∨ (∃ u v b, Walk c f u v u v ∧ E p (side b u) ∧ E q (side b v)) ∨
  ∃ (k : Nat) (s : System k) (a d : Fin k → Pair) (i : Fin k) (b : Bool),
    Fits c f s a ∧ Fits c f s d ∧ E p (side b (a i)) ∧ E q (side b (d i))

theorem admittedE (z : Close c f) (h : Requests c f) (l : Admitted c f p q) : E p q := by
  rcases l with e | ⟨_,_,b,r,u,v⟩ | ⟨_,_,_,_,i,b,r,t,u,v⟩
  · exact e
  · exact transE u (transE (sideE b (walkE z r)) (flipE v))
  · exact transE u (transE (sideE b (safe h r t i)) (flipE v))

theorem one (h : Requests c f) {b : Bool}
    (r : Accept f j b (H ·ₗ datum c p) p) (t : Accept f j b (H ·ₗ datum c q) q) :
    E p q := by
  let s : System 1 := ⟨fun _ => j, fun _ => b, fun _ => H⟩
  apply safe h (s := s) (a := fun _ => p) (d := fun _ => q) _ _ 0
  · exact fun _ => r
  · exact fun _ => t

end FrontierResearch.SuffixReturn.Rules
