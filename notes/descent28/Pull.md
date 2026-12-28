# Pull · Lean input

28 December 2026 · [ordinary argument](selective.md) · [axioms](../../results/descent28/Pull.txt)

Tests reflection by literal endpoint descent, its fixed-output consequence, representation of all covered fixed values, and the preimage and cancellation results. Menu, Region and Stops state the extra hypotheses where used. No compiler, separation or general count is verified.

SHA-256 `850e942352cb45b90645b1bf3090198a524e28d093c1671ede06f5348a3d47f7`

```lean
import FrontierResearch.RepresentedActions.Range

/- The list has ordinary data, ordinary successor requests, and extra
   requests on arbitrary terms that need not visibly be codes. -/
namespace Selective
open FrontierResearch T Stages Recurrence LiteralReturn RepresentedActions.Tags
open Injective (box subBox boxCongr project it itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y R P Q : Closed} {c : Stages.Data} {k : Nat}

inductive Print (s : System α) (c : Stages.Data) (admit : Closed → α → Prop) :
    Closed → α → Prop where
  | raw {X x} : s.code X x → Print s c admit (dataTag X) x
  | next {X x} : s.code X x → Print s c admit (stepTag (lab c X)) (s.step x)
  | extra {X x} : admit X x → Print s c admit (stepTag X) x

structure Menu (s : System α) (c : Stages.Data) (admit : Closed → α → Prop) where
  assign : Closed → α
  raw : ∀ {X x}, s.code X x → assign (dataTag X) = x
  number : ∀ {i j}, Beta (last c i) (last c j) → i = j
  pairs : ∀ k, assign (entry c k) = assign (twice c k)
  print : LiteralReturn.Address → Closed
  stop : ∀ i, Print s c admit (print i) (assign (program c i))
  builds : ∀ i, Dispatch.Builds c i (print i)
  covers : ∀ {M a}, Print s c admit M a →
    ∃ k, Beta M (entry c k) ∧ Beta (dataTag (s.rep a)) (twice c k)

variable {s : System α} {a b d : α} {admit : Closed → α → Prop}
variable (m : Menu s c admit)
include m

theorem present (h : Print s c admit X a) : Beta (J c X) (copy s c a) := by
  obtain ⟨i,l,r⟩ := m.covers h
  have q : Beta (classifier c ·ₗ X) (classifier c ·ₗ dataTag (s.rep a)) :=
    (Beta.app .refl l).trans ((Links.realize c i).trans (.app .refl r.symm))
  have u : Beta (classifier c ·ₗ X) (J c X) := .root
  exact u.symm.trans (q.trans .root)

theorem label (h : s.code X a) : Beta (lab c X) (copy s c a) :=
  present m (.raw h)

theorem step (a : α) : Beta (action c ·ₗ copy s c a) (copy s c (s.step a)) :=
  (unary _ _).trans (present m (.next (s.valid a)))

theorem special (h : admit X a) : Beta (action c ·ₗ X) (copy s c a) :=
  (unary _ _).trans (present m (.extra h))

/-- A nontrivial identification can only occur in the forward set of
    the designated extra labels, saturated under actual equality. -/
structure Region (s : System α) (c : Stages.Data) (admit : Closed → α → Prop)
    (bad : α → Prop) : Prop where
  admitted : ∀ {X a}, admit X a → bad a
  forward : ∀ {a}, bad a → bad (s.step a)
  sat : ∀ {a b}, Beta (copy s c a) (copy s c b) → bad a → bad b

def Tied (s : System α) (c : Stages.Data) (bad : α → Prop) (a b : α) :=
  a = b ∨ (Beta (copy s c a) (copy s c b) ∧ bad a ∧ bad b)

variable {bad : α → Prop}

omit m in
theorem backwards (p : Tied s c bad a b) : Tied s c bad b a := by
  rcases p with rfl | ⟨p,h,g⟩
  · exact .inl rfl
  · exact .inr ⟨p.symm,g,h⟩

omit m in
theorem append (p : Tied s c bad a b) (q : Tied s c bad b d) : Tied s c bad a d := by
  rcases p with rfl | ⟨p,h,g₀⟩
  · exact q
  rcases q with rfl | ⟨q,_,g⟩
  · exact .inr ⟨p,h,g₀⟩
  · exact .inr ⟨p.trans q,h,g⟩

variable (rgn : Region s c admit bad)
include rgn

theorem lifted (p : Tied s c bad a b) : Tied s c bad (s.step a) (s.step b) := by
  rcases p with rfl | ⟨p,h,g⟩
  · exact .inl rfl
  · exact .inr ⟨(step m a).symm.trans ((Beta.app .refl p).trans (step m b)),
        rgn.forward h, rgn.forward g⟩

theorem leftExtra (p : admit X a) (q : Print s c admit Y b)
    (u : Beta (stepTag X) Y) : Tied s c bad a b := by
  have e := (present m (.extra p)).symm.trans ((congrJ c u).trans (present m q))
  exact .inr ⟨e, rgn.admitted p, rgn.sat e (rgn.admitted p)⟩

def Lower (s : System α) (c : Stages.Data) (bad : α → Prop) (n : Nat) : Prop :=
  ∀ {a b X Y P}, s.code X a → s.code Y b → Red (lab c X) P → Red (lab c Y) P →
      nodes P < n → Tied s c bad a b

theorem exposed (h : Print s c admit X a) (g : Print s c admit Y b)
    (l : Red X P) (r : Red Y P) (lt : nodes P < k) (ih : Lower s c bad k) :
    Tied s c bad a b := by
  cases h with
  | extra h => exact leftExtra m rgn h g (l.sound.trans r.sound.symm)
  | raw h =>
    cases g with
    | extra g => exact backwards (leftExtra m rgn g (.raw h) (r.sound.trans l.sound.symm))
    | raw g =>
      obtain ⟨_,_,u,v,_⟩ := joinBox l r
      exact .inl (s.unique h g (u.sound.trans v.sound.symm))
    | next g => obtain ⟨e,_⟩ := joinBox l r; contradiction
  | next h =>
    cases g with
    | extra g => exact backwards (leftExtra m rgn g (.next h) (r.sound.trans l.sound.symm))
    | raw g => obtain ⟨e,_⟩ := joinBox l r; contradiction
    | next g =>
      obtain ⟨_,_,u,v,w⟩ := joinBox l r
      exact lifted m rgn (ih h g u v (Nat.lt_trans w lt))

omit m rgn in
theorem packed (p : Print s c admit X a) (l : Red X P) : ∃ u v, P = box u v := by
  cases p <;> obtain ⟨_,_,u,_⟩ := boxRed l <;> exact ⟨_,_,u⟩

omit rgn in
theorem split (h : RepresentedActions.Read.Source s c X) (r : Red X R) :
    (∃ i y z, X = program c i ∧ R = y ·ₗ z ∧ Red (last c i) z) ∨
    ∃ M, Print s c admit M (m.assign X) ∧ Red M R := by
  rcases h with ⟨_,_,rfl,h⟩ | ⟨i,rfl⟩
  · rw [m.raw h]
    exact .inr ⟨_,.raw h,r⟩
  rcases Dispatch.stops (m.builds i) r with ⟨_,_,p,q⟩ | v
  · exact .inl ⟨_,_,_,rfl,p,q⟩
  · exact .inr ⟨_,m.stop i,v⟩

theorem walk (h : s.code P a) (g : s.code Q b) (ih : Lower s c bad k)
    (path : Links.Chain c (dataTag P) (dataTag Q) k X Y) :
    Tied s c bad (m.assign X) (m.assign Y) := by
  induction path with
  | refl => exact .inl rfl
  | link i => exact .inl (m.pairs i)
  | symm _ p => exact backwards p
  | trans _ _ p q => exact append p q
  | join u v l r lt =>
    rcases split m (RepresentedActions.Read.vertex h g u) l with ⟨i,_,_,rfl,f,d⟩ | ⟨_,p,t⟩ <;>
      rcases split m (RepresentedActions.Read.vertex h g v) r with ⟨j,_,_,rfl,f',d'⟩ | ⟨_,q,w⟩
    · have e := (app.inj (f.symm.trans f')).2
      rw [e] at d
      cases m.number (d.sound.trans d'.sound.symm)
      exact .inl rfl
    · obtain ⟨_,_,e⟩ := packed q w
      cases f.symm.trans e
    · obtain ⟨_,_,e⟩ := packed p t
      cases f'.symm.trans e
    · exact exposed m rgn p q t w lt ih

theorem descend {a b X Y R} (h : s.code X a) (g : s.code Y b) (l : Red (lab c X) R)
    (r : Red (lab c Y) R) : Tied s c bad a b := by
  have ih : Lower s c bad (nodes R) := by
    intro _ _ _ _ _ p q u v _
    exact descend p q u v
  have z := walk m rgn h g ih (Links.extract l r)
  rwa [m.raw h,m.raw g] at z
termination_by nodes R

theorem reflect (e : Beta (copy s c a) (copy s c b)) : Tied s c bad a b := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact descend m rgn (s.valid a) (s.valid b) l r

omit rgn
def Fixed (c : Stages.Data) (X : Closed) := Beta (action c ·ₗ X) X

omit m in
theorem move (u : Beta X Y) (v : Fixed c X) : Fixed c Y :=
  (Beta.app .refl u.symm).trans (v.trans u)

/-- The only new question in this policy is collision over fixed outputs. -/
theorem fixedOnly (cert : ∀ {Z x}, admit Z x → Fixed c Z)
    (e : Beta (copy s c a) (copy s c b)) :
    a = b ∨ Fixed c (copy s c a) := by
  let f := fun x => Fixed c (copy s c x)
  have region : Region s c admit f := by
    constructor
    · intro Z x q
      exact move ((cert q).symm.trans (special m q)) (cert q)
    · intro x p
      exact move ((show Fixed c (copy s c x) from p).symm.trans (step m x)) p
    · intro x y g p
      exact move g p
  rcases reflect m region e with rfl | ⟨_,u,_⟩
  · exact .inl rfl
  · exact .inr u

/-- Cover all the fixed inputs, with no syntactic restriction on their source. -/
theorem cover (A : α → Prop) (all : ∀ {X}, Fixed c X → ∃ a, A a ∧ admit X a)
    (p : Fixed c X) : ∃ a, A a ∧ Beta X (copy s c a) := by
  obtain ⟨x,h,g⟩ := all p
  exact ⟨x,h,p.symm.trans (special m g)⟩

theorem attained (ha : s.step a = a) : Fixed c (copy s c a) := by
  have p := step m a
  rwa [ha] at p

/-- Fixed codes are precisely the codes identified with their step. -/
theorem returns
    (a : α) : Fixed c (copy s c a) ↔ Beta (copy s c (s.step a)) (copy s c a) :=
  ⟨fun p => (step m a).symm.trans p, fun p => (step m a).trans p⟩

end Selective
#print axioms Selective.reflect
#print axioms Selective.fixedOnly
#print axioms Selective.cover
#print axioms Selective.attained
#print axioms Selective.returns
/- Append after Selective. Every request was for a fixed input with
   a stationary target. Prove cancellation by transporting a preimage. -/
namespace Selective
open FrontierResearch T Stages Recurrence LiteralReturn RepresentedActions.Tags
open Injective (box boxCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y R P Q : Closed} {c : Stages.Data} {k : Nat}
variable {s : System α} {a b : α} {admit : Closed → α → Prop}

structure Stops (s : System α) (c : Stages.Data) (admit : Closed → α → Prop) : Prop where
  inj : ∀ {a b}, s.step a = s.step b → a = b
  cert : ∀ {X a}, admit X a → Fixed c X
  target : ∀ {X a}, admit X a → s.step a = a

def Prev (s : System α) (c : Stages.Data) (X : Closed) (a : α) : Prop :=
  ∃ b, s.step b = a ∧ Beta X (copy s c b)

def Reads (s : System α) (c : Stages.Data) (X M : Closed) : Prop :=
  Beta M (stepTag X) ∨ ∃ Y a, Beta M (dataTag Y) ∧ s.code Y a ∧ Prev s c X a

theorem readCongr (e : Beta P Q) : Reads s c X P ↔ Reads s c X Q := by
  constructor
  · rintro (p | ⟨y,z,g,h,t⟩)
    · exact .inl (e.symm.trans p)
    · exact .inr ⟨y,z,e.symm.trans g,h,t⟩
  · rintro (p | ⟨y,z,g,h,t⟩)
    · exact .inl (e.trans p)
    · exact .inr ⟨y,z,e.trans g,h,t⟩

theorem unbox {i j : Nat} (p : Beta (box X (witness i)) (box Y (witness j))) :
    i = j ∧ Beta X Y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp p
  obtain ⟨e,_,u,v,_⟩ := joinBox l r
  exact ⟨e,u.sound.trans v.sound.symm⟩

theorem readStep : Reads s c X (stepTag Y) ↔ Beta X Y := by
  constructor
  · rintro (p | ⟨_,_,p,_⟩)
    · exact (unbox p).2.symm
    · have h := (unbox p).1; contradiction
  · exact fun p => .inl (boxCongr p.symm .refl)

theorem readData (v : s.code Y a) : Reads s c X (dataTag Y) ↔ Prev s c X a := by
  constructor
  · rintro (p | ⟨_,_,p,h,t⟩)
    · have f := (unbox p).1; contradiction
    · cases s.unique v h (unbox p).2; exact t
  · exact fun u => .inr ⟨_,_,.refl,v,u⟩

variable (m : Menu s c admit) (z : Stops s c admit)
include m z

omit m in
theorem stepValue (p : Beta Y (copy s c b)) :
    Reads s c X (stepTag Y) ↔ Prev s c X (s.step b) := by
  rw [readStep]
  constructor
  · exact fun q => ⟨b,rfl,q.trans p⟩
  · rintro ⟨a,e,t⟩
    cases z.inj e
    exact t.trans p.symm

theorem origin (q : Print s c admit Y a) : Reads s c X Y ↔ Prev s c X a := by
  cases q with
  | raw h => exact readData h
  | next h => exact stepValue z (label m h)
  | extra h =>
    have e := stepValue (X := X) z ((z.cert h).symm.trans (special m h))
    rwa [z.target h] at e

theorem supplied (i : LiteralReturn.Address) :
    Reads s c X (program c i) ↔ Prev s c X (m.assign (program c i)) :=
  (readCongr (Dispatch.reaches (m.builds i)).sound).trans (origin m z (m.stop i))

theorem sameRead (e : Beta (J c P) (J c Q)) : Reads s c X P ↔ Reads s c X Q := by
  have t : Beta (classifier c ·ₗ P) (classifier c ·ₗ Q) :=
    Beta.trans .root (e.trans (Beta.symm .root))
  refine Links.least (D := fun u v => Reads s c X u ↔ Reads s c X v)
    (fun p => readCongr p) (fun p => p.symm) (fun p q => p.trans q) ?_ t
  intro i
  have l := supplied (X := X) m z (i,false)
  have r := supplied (X := X) m z (i,true)
  exact l.trans ((congrArg (Prev s c X) (m.pairs i)).to_iff.trans r.symm)

theorem injective : Injective.OneToOne (action c) := by
  intro U V e
  have t := sameRead (X := U) m z ((unary c U).symm.trans (e.trans (unary c V)))
  exact readStep.mp (t.mp (.inl .refl))

theorem preimage : Beta (action c ·ₗ X) (copy s c a) ↔ Prev s c X a := by
  constructor
  · intro e
    have t := sameRead (X := X) m z ((unary c X).symm.trans e)
    exact (readData (s.valid _)).mp (t.mp (.inl .refl))
  · rintro ⟨u,rfl,t⟩
    exact (Beta.app .refl t).trans (step m _)

theorem back (h : Fixed c (copy s c a)) : ∃ b, s.step b = a ∧ Fixed c (copy s c b) := by
  obtain ⟨b,q,p⟩ := (preimage m z).mp h
  exact ⟨b,q,move p h⟩

end Selective
#print axioms Selective.injective
#print axioms Selective.preimage
#print axioms Selective.back
```
