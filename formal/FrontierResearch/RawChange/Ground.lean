import FrontierResearch.Projection
import FrontierResearch.PairedReturn.Read

/-! Congruences on closed terms. The largest set of generators used for
    the passive tests identifies all slot encodings. -/
namespace FrontierResearch.RawChange.Ground
open T Factor Slots Projection SwapLabels PairedReturn.Marks PairedReturn.Read
local infixl:70 " ·ₗ " => T.app

abbrev Rel := Closed → Closed → Prop

structure Theory (r : Rel) : Prop where
  base : ∀ {a b}, Beta a b → r a b
  flip : ∀ {a b}, r a b → r b a
  chain : ∀ {a b c}, r a b → r b c → r a c
  apply : ∀ {a b x y}, r a b → r x y → r (a ·ₗ x) (b ·ₗ y)

inductive Gen (g : Rel) : Rel where
  | base {a b} : Beta a b → Gen g a b
  | add {a b} : g a b → Gen g a b
  | flip {a b} : Gen g a b → Gen g b a
  | chain {a b c} : Gen g a b → Gen g b c → Gen g a c
  | apply {a b x y} : Gen g a b → Gen g x y → Gen g (a ·ₗ x) (b ·ₗ y)

variable {a b c d x y z C : Closed} {g r : Rel}

theorem betaTheory : Theory Beta := ⟨fun h => h, Beta.symm, Beta.trans, Beta.app⟩

theorem generated (g : Rel) : Theory (Gen g) :=
  ⟨Gen.base, Gen.flip, Gen.chain, Gen.apply⟩

theorem least (k : Theory r) (inc : ∀ {x y}, g x y → r x y) (e : Gen g x y) : r x y := by
  induction e with
  | base b => exact k.base b
  | add h => exact inc h
  | flip _ h => exact k.flip h
  | chain _ _ h j => exact k.chain h j
  | apply _ _ h j => exact k.apply h j

theorem hold (k : Theory r) (x : Closed) : r x x := k.base .refl

theorem context (k : Theory r) (f : Closed) (e : r x y) : r (f ·ₗ x) (f ·ₗ y) :=
  k.apply (hold k f) e

theorem along (k : Theory r) (e : r x y) (u : Beta x a) (v : Beta y b) : r a b :=
  k.chain (k.flip (k.base u)) (k.chain e (k.base v))

theorem boxEq (k : Theory r) (e : r a b) (f : r c d) :
    r (Injective.box a c) (Injective.box b d) := by
  let pair : Closed := lam (lam (Injective.box (var (some none)) (var none)))
  have eval (x y : Closed) : Beta (pair ·ₗ x ·ₗ y) (Injective.box x y) := by
    apply Beta.trans (Beta.app Beta.root .refl)
    rw [sub,Injective.subBox]
    apply Beta.trans Beta.root
    simp only [Injective.subBox,sub,up,plug,cancel]
    exact .refl
  exact along k (k.apply (context k pair e) f) (eval _ _) (eval _ _)

theorem labels (k : Theory r) (e : r a b) (f : r c d) :
    r (label C a c) (label C b d) := context k C (boxEq k e f)

theorem slots (k : Theory r) (e : r a b) (f : r c d) :
    r (enc a c) (enc b d) := k.apply (context k (w ·ₗ w) e) f

def AnySlot (x y : Closed) : Prop :=
  ∃ a b c d, x = enc a b ∧ y = enc c d

abbrev Passive := Gen AnySlot

theorem allSlots (a b c d : Closed) : Passive (enc a b) (enc c d) :=
  .add ⟨a,b,c,d,rfl,rfl⟩

/-- Every witness observation is invariant in all closed contexts. -/
def Tests (x y : Closed) : Prop :=
  ∀ (k : Closed) (n : Nat), Beta (k ·ₗ x) (witness n) ↔ Beta (k ·ₗ y) (witness n)

def plugArg (k a : Closed) := lam (ren some k ·ₗ (ren some a ·ₗ var none))
def plugFn (k a : Closed) := lam (ren some k ·ₗ (var none ·ₗ ren some a))

theorem argEq (k a x : Closed) : Beta (plugArg k a ·ₗ x) (k ·ₗ (a ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact .refl

theorem fnEq (k a x : Closed) : Beta (plugFn k a ·ₗ x) (k ·ₗ (x ·ₗ a)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact .refl

theorem testsTheory : Theory Tests := by
  constructor
  · intro x y e k n
    exact ⟨fun h => (Beta.app .refl e.symm).trans h,
      fun h => (Beta.app .refl e).trans h⟩
  · intro x y h k n
    exact (h k n).symm
  · intro x y z h j k n
    exact (h k n).trans (j k n)
  · intro a b x y h j k n
    constructor
    · intro p
      have q := (h (plugFn k x) n).mp ((fnEq _ _ _).trans p)
      have t := (fnEq k x b).symm.trans q
      exact (argEq k b y).symm.trans ((j (plugArg k b) n).mp ((argEq _ _ _).trans t))
    · intro p
      have q := (j (plugArg k b) n).mpr ((argEq _ _ _).trans p)
      have t := (argEq k b x).symm.trans q
      exact (fnEq k x a).symm.trans ((h (plugFn k x) n).mpr ((fnEq _ _ _).trans t))

theorem carry {n : Nat} (a b c d k : Closed)
    (h : Beta (k ·ₗ enc a b) (witness n)) : Beta (k ·ₗ enc c d) (witness n) := by
  have t := witnessMeet ((inputs k a b).left h)
  exact witnessMeet ((inputs k c d).symm.left t)

theorem passiveTests (h : Passive x y) : Tests x y := by
  refine least testsTheory ?_ h
  rintro _ _ ⟨a,b,c,d,rfl,rfl⟩ k n
  exact ⟨carry a b c d k,carry c d a b k⟩

theorem exactWitness {n : Nat} (h : Passive x (witness n)) : Beta x (witness n) := by
  have e (t : Closed) : Beta (ident ·ₗ t) t := Beta.root
  exact (e x).symm.trans ((passiveTests h ident n).mpr (e _))

theorem separate {m n : Nat} (h : Passive (witness m) (witness n)) : m = n :=
  witnessDistinct m n (exactWitness h)

theorem passiveLabels (data : ∀ a b, Beta (x ·ₗ out C a b) (label C a b))
    (a b c d : Closed) : Passive (label C a b) (label C c d) :=
  along (generated _) (context (generated _) x (allSlots _ _ _ _)) (data a b) (data c d)

end FrontierResearch.RawChange.Ground
