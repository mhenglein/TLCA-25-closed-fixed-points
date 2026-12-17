"""Test the forced restart and the one-sided comparison bound on actual syntax."""
print(r"""import FrontierResearch.OpenLabels.Fill
import FrontierResearch.Directed.Delay

open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Directed.Budget FrontierResearch.OpenLabels
open FrontierResearch.Bohm
set_option autoImplicit false
namespace Sites

-- A predicate on fillings, with separate choices for duplicated leaves.
abbrev Pool := Closed → Prop
def next {V : Type} (s : V → Bool) : Option V → Bool
  | none => false
  | some x => s x

inductive Layer (p : Pool) : {V : Type} → (V → Bool) → T V → T V → Prop where
  | free {V : Type} {s : V → Bool} {x : V} :
      s x = false → Layer p s (var x) (var x)
  | hole {V : Type} {s : V → Bool} {x : V} {X : Closed} :
      s x = true → Wait.Zero X → p X → Layer p s (var x) (closedIn X)
  | ap {V : Type} {s : V → Bool} {m n u v : T V} :
      Layer p s m n → Layer p s u v → Layer p s (app m u) (app n v)
  | abs {V : Type} {s : V → Bool} {m n : T (Option V)} :
      Layer p (next s) m n → Layer p s (lam m) (lam n)

variable {V U : Type} {p q : Pool} {s : V → Bool} {t : U → Bool} {a b c : T V}

theorem rename (h : Layer p s a b) (r : V → U) (e : ∀ x, t (r x) = s x) :
    Layer p t (ren r a) (ren r b) := by
  induction h generalizing U with
  | free w => exact .free ((e _).trans w)
  | hole w z f =>
    rw [Fill.renClosed]
    exact .hole ((e _).trans w) z f
  | ap _ _ i j => exact .ap (i r e) (j r e)
  | abs _ ih =>
    apply Layer.abs
    apply ih
    intro x
    cases x with
    | none => rfl
    | some x => exact e x

theorem subst (h : Layer p s a b) {f g : V → T U}
    (plain : ∀ x, s x = false → Layer p t (f x) (g x))
    (kept : ∀ x, s x = true → ∃ y, f x = var y ∧ t y = true) :
    Layer p t (sub f a) (sub g b) := by
  induction h generalizing U with
  | free e => exact plain _ e
  | hole e z r =>
    obtain ⟨_,w,k⟩ := kept _ e
    rw [sub,w,closedSub]
    exact .hole k z r
  | ap _ _ l r => exact .ap (l plain kept) (r plain kept)
  | abs _ ih =>
    apply Layer.abs
    apply ih
    · intro x e
      cases x with
      | none => exact .free rfl
      | some x => exact rename (plain x e) some (fun _ => rfl)
    · intro x e
      cases x with
      | none => cases e
      | some x =>
        obtain ⟨y,w,k⟩ := kept x e
        exact ⟨some y,by rw [up,w]; rfl,k⟩

theorem contract {x y : T (Option V)} (h : Layer p (next s) x y) (k : Layer p s a b) :
    Layer p s (sub (plug a) x) (sub (plug b) y) := by
  apply subst h
  · intro i e
    cases i with
    | none => exact k
    | some => exact .free e
  · intro i e
    cases i with
    | none => cases e
    | some x => exact ⟨x,rfl,e⟩

theorem binder {y : T (Option V)} (h : Layer p s a (lam y)) :
    ∃ x, a = lam x ∧ Layer p (next s) x y := by
  generalize e : lam y = k at h
  cases h with
  | abs u => cases e; exact ⟨_,rfl,u⟩
  | @hole _ _ _ X _ z _ =>
    cases X with
    | lam => exact (z _ .refl).elim
    | _ => cases e
  | _ => cases e

-- Test a full parallel step, including simultaneous substitution and copying.
theorem charge (tick : ∀ x y, p x → Par x y → q y)
    (h : Layer p s a b) (step : Par b c) :
    ∃ u, Par a u ∧ Layer q s u c := by
  induction h with
  | free e => cases step; exact ⟨_,.var _,.free e⟩
  | hole e z r =>
    obtain ⟨_,u,rfl⟩ := Recurrence.unrenameStep _ step
    exact ⟨_,.var _,.hole e (fun _ t => z _ (.step u t)) (tick _ _ r u)⟩
  | abs _ ih =>
    cases step with
    | lam g =>
      obtain ⟨_,v,w⟩ := ih g
      exact ⟨_,.lam v,.abs w⟩
  | ap l _ ih jh =>
    cases step with
    | app d f =>
      obtain ⟨_,v,w⟩ := ih d
      obtain ⟨_,u,k⟩ := jh f
      exact ⟨_,.app v u,.ap w k⟩
    | root d f =>
      obtain ⟨_,rfl,_⟩ := binder l
      obtain ⟨_,v,w⟩ := ih (.lam d)
      obtain ⟨_,u,k⟩ := jh f
      cases v with
      | lam v =>
        cases w with
        | abs z => exact ⟨_,.root v u,contract z k⟩

-- A weak head step that exists in the open layer makes no change to the pool.
theorem forFree (h : Layer p s a b) (step : Head a c) :
    ∃ v, Head b v ∧ Layer p s c v := by
  induction step generalizing b with
  | root =>
    cases h with
    | ap l r =>
      cases l with
      | abs a => exact ⟨_,.root,contract a r⟩
  | left _ ih =>
    cases h with
    | ap l r =>
      obtain ⟨_,k,m⟩ := ih l
      exact ⟨_,.left k,.ap m r⟩

def one (_ : Unit) : Bool := true
def Blind (g : T Unit) := ∀ u, Red g u → ∃ v, Head u v

theorem continuation {g m : T Unit} {x y : T Unit} (blind : Blind g)
    (start : Red g m) (layer : Layer p one m x) (wh : Path x y) :
    ∃ n, Red g n ∧ Layer p one n y := by
  induction wh generalizing m with
  | refl => exact ⟨_,start,layer⟩
  | step u _ ih =>
    obtain ⟨_,r⟩ := blind _ start
    obtain ⟨_,v,w⟩ := forFree layer r
    cases v.det u
    exact ih (start.trans (.step r.par .refl)) w

theorem changePool (f : ∀ x, p x → q x) (h : Layer p s a b) : Layer q s a b := by
  induction h with
  | free a => exact .free a
  | hole e z r => exact .hole e z (f _ r)
  | ap _ _ l r => exact .ap l r
  | abs _ ih => exact .abs ih

theorem whRen (h : Path a b) (f : V → U) : Path (ren f a) (ren f b) := by
  induction h with
  | refl => exact .refl
  | step g z ih =>
    refine .step ?_ ih
    clear ih z
    induction g with
    | root => rw [contractRen]; exact .root
    | left _ h => exact .left h

-- The initial k+1 phases are charged along a single branch, not globally.
-- wait i x includes all still pending stages reachable within i ticks.
structure Machine where
  w : Closed
  k : Nat
  g : T Unit
  wait : Nat → Pool

namespace Machine
variable (m : Machine)

def paid (i : Nat) (X : Closed) : Prop :=
  Red m.w X ∧ (m.wait i X ∨
    ∃ (_ : m.k+1 ≤ i) (u : T Unit), Red m.g u ∧
      Layer (fun y => paid (i-(m.k+1)) y) one u (closedIn X))
termination_by i
decreasing_by omega

def ticks := ∀ i X Y, m.wait i X → Red m.w X → Par X Y → m.paid (i+1) Y

theorem advance (tick : m.ticks) (i : Nat) (X Y : Closed)
    (h : m.paid i X) (s : Par X Y) : m.paid (i+1) Y := by
  induction i using Nat.strongRecOn generalizing X Y with
  | ind i ih =>
    rw [paid] at h
    obtain ⟨r,p|⟨b,u,g,l⟩⟩ := h
    · exact tick _ _ _ p r s
    · have inner := ih (i-(m.k+1)) (by omega)
      obtain ⟨v,d,e⟩ := charge inner l (s.rename Empty.elim)
      rw [paid]
      refine ⟨r.trans (.step s .refl),.inr ⟨by omega,v,g.trans (.step d .refl),?_⟩⟩
      rw [show (i+1)-(m.k+1) = (i-(m.k+1))+1 by omega]
      exact e

theorem add (tick : m.ticks) {i n : Nat} {X Y : Closed}
    (h : m.paid i X) (r : Rounds n X Y) : m.paid (i+n) Y := by
  induction r generalizing i with
  | done => exact h
  | more u _ ih =>
    rw [show ∀ j l, j+(l+1)=(j+1)+l from fun j l => by omega]
    exact ih (m.advance tick _ _ _ h u)

def released (x : Closed) := ∀ i, ¬ m.wait i x

theorem gratis (blind : Blind m.g) {i : Nat} {X Y : Closed}
    (h : m.paid i X) (rel : m.released X) (r : Path X Y) :
    m.paid i Y := by
  rw [paid] at h ⊢
  obtain ⟨a,h|⟨e,b,g,l⟩⟩ := h
  · exact (rel _ h).elim
  · obtain ⟨_,f,w⟩ := continuation blind g l (whRen r Empty.elim)
    exact ⟨a.trans r.red,.inr ⟨e,_,f,w⟩⟩

def far (R X : Closed) : Prop :=
  Red m.w X ∧ ¬ Compare m.k X R ∧
    (m.released X → ∀ y, Path X y → ¬ Compare m.k y R)

-- A single R-reduct with an actual g-layer. All surviving holes are
-- expensive in the forward direction, even if the fillings are different.
theorem expensive (tick : m.ticks) (blind : Blind m.g) (start : m.wait 0 m.w)
    (R : Closed) (same : Beta m.w R) (block : ∀ T, Red R T → m.released T) :
    ∃ T u, Red R T ∧ Red m.w T ∧ Red m.g u ∧ Layer (m.far R) one u (closedIn T) := by
  let joins (n : Nat) := ∃ t, Red R t ∧ m.paid n t
  have attain : ∃ n, joins n := by
    obtain ⟨n,t,d,r⟩ := compareIff.mp same
    have a : m.paid 0 m.w := by rw [paid]; exact ⟨.refl,.inl start⟩
    exact ⟨n,t,r,by simpa using m.add tick a d⟩
  have least : ∃ n, joins n ∧ ∀ j, j < n → ¬ joins j := by
    obtain ⟨n,h⟩ := attain
    induction n using Nat.strongRecOn with
    | ind i ih =>
      by_cases k : ∃ j, j < i ∧ joins j
      · obtain ⟨_,a,b⟩ := k
        exact ih _ a b
      · exact ⟨_,h,fun j u v => k ⟨j,u,v⟩⟩
  obtain ⟨n,⟨T,r,h⟩,min⟩ := least
  rw [paid] at h
  obtain ⟨t,a|⟨b,u,g,l⟩⟩ := h
  · exact (block _ r _ a).elim
  · have costly (x : Closed) (w : m.paid (n-(m.k+1)) x) : ¬ Compare m.k x R := by
      rintro ⟨y,d,z⟩
      exact min (n-(m.k+1)+m.k) (by omega) ⟨y,z,m.add tick w d⟩
    refine ⟨T,u,r,t,g,?_⟩
    exact changePool (fun x w => ⟨by rw [paid] at w; exact w.1,
      costly x w,fun a _ b => costly _ (m.gratis blind w a b)⟩) l

end Machine

-- A normal decoder Q has Q I ->* F. All advances before release are forced.
namespace Driver
open Directed.Delay Factor
local infixl:70 " ·ₗ " => T.app
variable {Q F : Closed} {h r : Nat}

def halfAt (h : Nat) (Q : Closed) : Closed :=
  lam (lam (var none ·ₗ closedIn Q ·ₗ I ·ₗ
    (chain h (var none ·ₗ var (some none)) ·ₗ var (some none) ·ₗ var none)))

def piece (h : Nat) (Q : Closed) := suspend h (halfAt h Q)
def W (h : Nat) (Q : Closed) := chain h (I ·ₗ piece h Q) ·ₗ piece h Q ·ₗ I
def row (h r : Nat) (Q : Closed) :=
  chain r (suspend r (halfAt h Q)) ·ₗ piece h Q ·ₗ I
def last (h : Nat) (Q : Closed) : Closed :=
  (lam (var none ·ₗ closedIn Q ·ₗ I ·ₗ
    (chain h (var none ·ₗ ren some (piece h Q)) ·ₗ ren some (piece h Q) ·ₗ var none))) ·ₗ I
def core (Q : Closed) : Closed := I ·ₗ Q ·ₗ I
def openCore (Q : Closed) : T Unit := closedIn (core Q) ·ₗ var ()

theorem halfOK (h : Nat) (q : normal Q = true) : normal (halfAt h Q) = true := by
  obtain ⟨u,v⟩ := neutral h (var none ·ₗ var (some (none : Option Empty))) rfl rfl
  simp only [halfAt,normal,u,v,closedIn,BohmSeed.normalRen,q]
  rfl

theorem pieceOK (h : Nat) (q : normal Q = true) : normal (piece h Q) = true :=
  suspendNormal _ (halfOK h q)

theorem redTick {b : T (Option Empty)} {y : Closed}
    (a : normal b = true) (e : normal y = true) :
    Tick (lam b ·ₗ y) (sub (plug y) b) := by
  refine ⟨rfl,?_⟩
  intro x h
  cases h with
  | app l r =>
    left
    have z : normal (lam b) = true := a
    rw [normalRigid z l,normalRigid e r]
  | root l r => right; rw [normalRigid a l,normalRigid e r]

theorem startTick (h : Nat) (q : normal Q = true) : Tick (W h Q) (row h h Q) :=
  (((redTick (b:=var none) rfl (pieceOK h q)).spine h).arg (pieceOK h q)).arg rfl

theorem rowTick (h r : Nat) (q : normal Q = true) :
    Tick (row h (r+1) Q) (row h r Q) :=
  (((tick (suspendNormal r (halfOK h q))).spine r).arg (pieceOK h q)).arg rfl

theorem middleTick (h : Nat) (q : normal Q = true) :
    Tick (row h 0 Q) (last h Q) := by
  let b : T (Option Empty) := lam (var none ·ₗ closedIn Q ·ₗ I ·ₗ
    (chain h (var none ·ₗ var (some none)) ·ₗ var (some none) ·ₗ var none))
  have a : normal b = true := halfOK h q
  have t := (redTick a (pieceOK h q)).arg (p := I) rfl
  simp only [b,sub,plug,up,closedSub,subChain] at t
  exact t

theorem endTick (h : Nat) (q : normal Q = true) :
    Tick (last h Q) (core Q ·ₗ W h Q) := by
  let b : T (Option Empty) := var none ·ₗ closedIn Q ·ₗ I ·ₗ
    (chain h (var none ·ₗ ren some (piece h Q)) ·ₗ ren some (piece h Q) ·ₗ var none)
  have a : normal b = true := by
    have p := (BohmSeed.normalRen some (piece h Q)).trans (pieceOK h q)
    have d : normal (var none ·ₗ ren some (piece h Q)) = true := by
      rw [normal,p]; rfl
    obtain ⟨u,v⟩ := neutral h _ d rfl
    simp only [b,normal,u,v,p,closedIn,BohmSeed.normalRen,q]
    rfl
  have t := redTick a (y:=I) rfl
  simp only [b,sub,plug,closedSub,subChain,cancel,closedSelf] at t
  exact t

theorem go (h : Nat) : Red (W h Q) (core Q ·ₗ W h Q) := by
  apply Red.trans (Red.app (Red.app (chainRed h Generator.fire) .refl) .refl)
  apply Red.trans (Red.app (Red.app (strip h (halfAt h Q)) .refl) .refl)
  apply Red.trans (Red.app Generator.fire .refl)
  simp only [sub,plug,up,subChain,closedSub]
  apply Red.trans Generator.fire
  simp only [sub,plug,subChain,closedSub,cancel,closedSelf]
  exact .refl

theorem fixedHere (h : Nat) (decode : Red (Q ·ₗ I) F) : Fixed F (W h Q) := by
  have u : Red (core Q) F := (Red.app Generator.fire .refl).trans decode
  exact ((go h).trans (.app u .refl)).sound.symm

def pending (h : Nat) (Q : Closed) (i : Nat) (x : Closed) : Prop :=
  x = W h Q ∨ (∃ r, h+1 ≤ i+r ∧ x = row h r Q) ∨ (h+2 ≤ i ∧ x = last h Q)

def config (h : Nat) (Q : Closed) : Machine :=
  ⟨W h Q,h+2,openCore Q,pending h Q⟩

theorem initial (h : Nat) (Q : Closed) :
    (config h Q).wait 0 (W h Q) := .inl rfl

theorem sameClosed (v : Closed) :
    Layer (fun _ => False) (fun _ : V => false) (closedIn v) (closedIn v) := by
  have h : ∀ {A : Type} (t : T A), Layer (fun _ => False) (fun _ => false) t t := by
    intro A t
    induction t with
    | var _ => exact .free rfl
    | app _ _ h u => exact .ap h u
    | @lam A b i =>
      apply Layer.abs
      have e : next (fun _ : A => false) = (fun _ => false) := by
        funext x
        cases x <;> rfl
      rw [e]
      exact i
  exact h _

theorem closedLayer (v : Closed) (p : Pool) (t : V → Bool) :
    Layer p t (closedIn v) (closedIn v) := by
  have d : Layer p (fun _ : Empty => false) (closedIn v) (closedIn v) :=
    changePool (fun _ e => e.elim) (sameClosed v)
  rw [closedSelf] at d
  exact rename d Empty.elim (fun x => nomatch x)

theorem allTicks (h : Nat) (q : normal Q = true) (z : Wait.Zero (W h Q)) :
    (config h Q).ticks := by
  intro i X Y pen r s
  rw [Machine.paid]
  refine ⟨r.trans (.step s .refl),?_⟩
  rcases pen with rfl|⟨j,b,rfl⟩|⟨b,rfl⟩
  · rcases (startTick h q).2 _ s with rfl|rfl
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inl ⟨h,by omega,rfl⟩))
  · cases j with
    | zero =>
      rcases (middleTick h q).2 _ s with rfl|rfl
      · exact .inl (.inr (.inl ⟨0,by omega,rfl⟩))
      · exact .inl (.inr (.inr ⟨by omega,rfl⟩))
    | succ k =>
      rcases (rowTick h k q).2 _ s with rfl|rfl
      · exact .inl (.inr (.inl ⟨k+1,by omega,rfl⟩))
      · exact .inl (.inr (.inl ⟨k,by omega,rfl⟩))
  · rcases (endTick h q).2 _ s with rfl|rfl
    · exact .inl (.inr (.inr ⟨by omega,rfl⟩))
    · right
      have v : (config h Q).k + 1 ≤ i+1 := Nat.succ_le_succ b
      refine ⟨v,openCore Q,.refl,Layer.ap (closedLayer (core Q) _ _) (.hole rfl z ?_)⟩
      rw [Machine.paid]
      exact ⟨.refl,.inl (.inl rfl)⟩

theorem price (h : Nat) (q : normal Q = true) (z : Wait.Zero (W h Q))
    (blind : Blind (openCore Q)) (R : Closed) (same : Beta (W h Q) R)
    (block : ∀ T, Red R T → (config h Q).released T) :
    ∃ T u, Red R T ∧ Red (W h Q) T ∧ Red (openCore Q) u ∧
      Layer (fun X => Red (W h Q) X ∧ ¬ Compare (h+2) X R ∧
        ((config h Q).released X → ∀ y, Path X y → ¬ Compare (h+2) y R))
        one u (closedIn T) :=
  (config h Q).expensive (allTicks h q z) blind (initial h Q) R same block

#print axioms Sites.charge
#print axioms Sites.forFree
#print axioms Sites.continuation
#print axioms Sites.Machine.advance
#print axioms Sites.Machine.gratis
#print axioms Sites.Machine.expensive
#print axioms go
#print axioms fixedHere
#print axioms allTicks
#print axioms price

end Driver
end Sites""")
