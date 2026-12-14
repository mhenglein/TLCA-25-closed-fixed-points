import FrontierResearch.OpenFixedEquations.Engine

/-! A reading gives a one-variable expression for each pair of closed
fields. Its validity is required only at the assignment being tested. -/
namespace FrontierResearch.OpenFixedEquations.Choices
open T Factor BohmSeed Bohm Recurrence Probes Engine FiniteSections.Live
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

abbrev Reading := Key → T Unit
variable {B : Type} {p q r : Key} {e : Reading} {a b : T A}

def mark (e : Reading) (p q : Key) (x : T A) :=
  openPack (act p (useAt (e q) x))

def Valid (e : Reading) (x : T A) :=
  (∀ p, Beta (act p (useAt (e p) x)) (useAt (e p) x)) ∧
  ∀ p q, Related p q → Beta (useAt (e p) x) (useAt (e q) x)

theorem markSub (e : Reading) (p q : Key) (x : T A) (s : A → T B) :
    sub s (mark e p q x) = mark e p q (sub s x) := by
  simp only [mark,packSub,actSub,FiniteSections.Tag.changed]

theorem change (h : Valid e a) (u : Related p q) {s : Key} (v : Related r s) :
    Beta (mark e p r a) (mark e q s a) := packEq (actCongr u (h.2 _ _ v))

theorem print (h : Valid e a) (u : Related p q) {s : Key} (v : Related r s) :
    Beta (mark e p r a) (offers q (mark e s s a)) := by
  apply packEq
  exact (actCongr u (h.2 _ _ v)).trans
    ((actCongr (p := q) (q := q) ⟨.refl,.refl⟩ (h.1 s).symm).trans (read q _).symm)

theorem higher (h : Valid e a) : Valid e (ren some a) := by
  have v (p : Key) := Slots.instantiate (h.1 p) (fun i => var (some i))
  have w (p q : Key) (k : Related p q) := Slots.instantiate (h.2 p q k) (fun i => var (some i))
  simp only [actSub,FiniteSections.Tag.changed,← renAsSub] at v w
  exact ⟨v,w⟩

def op (p : Key) : Closed := lam (act p (var none))

theorem applyOp (p : Key) (a : T A) : Beta (closedIn (op p) ·ₗ a) (act p a) := by
  rw [closedIn,op,ren,renAsSub,actSub]
  apply Beta.trans .root
  rw [actSub]; exact .refl

theorem pointEq (h : Related p q) : Beta (point (op p)) (point (op q)) := by
  have u : Beta (op p) (op q) := .lam (actCongr h .refl)
  have v : Beta (delta (op p)) (delta (op q)) := .lam (.app (weaken u some) .refl)
  exact .app v v

theorem other (p : Key) :
    Beta (act p (closedIn (point (op p)) : T A)) (closedIn (point (op p))) :=
  (applyOp _ _).symm.trans (weaken (pointFixed (op p)) Empty.elim)

theorem iffRelated (v : Related q r) : Related q p ↔ Related r p :=
  ⟨fun h => ⟨v.1.symm.trans h.1,v.2.symm.trans h.2⟩,
   fun h => ⟨v.1.trans h.1,v.2.trans h.2⟩⟩

noncomputable def focus (p : Key) : Reading := by
  classical
  exact fun q => if Related q p then var () else closedIn (point (op q))

theorem here (h : Related q p) : useAt (focus p q) a = a := by
  rw [focus,if_pos h]; rfl

theorem there (h : ¬ Related q p) : useAt (focus p q) a = closedIn (point (op q)) := by
  rw [focus,if_neg h,useAt,closedSub]

theorem focusValid (h : Beta (act p a) a) : Valid (focus p) a := by
  constructor
  · intro q
    by_cases d : Related q p
    · rw [here d]; exact (actCongr d .refl).trans h
    rw [there d]; exact other _
  intro q r v
  by_cases d : Related q p
  · rw [here d,here ((iffRelated v).mp d)]
    exact .refl
  rw [there d,there (mt (iffRelated v).mpr d)]
  exact weaken (pointEq v) Empty.elim

end FrontierResearch.OpenFixedEquations.Choices
