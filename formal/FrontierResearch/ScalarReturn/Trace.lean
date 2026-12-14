import FrontierResearch.ScalarReturn.Raw

/-! Consequences for every choice of raw answers. There is no coherence hypothesis across inputs. -/
namespace FrontierResearch.ScalarReturn.Trace
open T Factor Slots Projection SwapLabels RawChange RawChange.Ground RawChange.Colors
open RawChange.Patterns RawChange.Single _root_.FrontierResearch.ScalarReturn.Stream Names Stop Raw
local infixl:70 " ·ₗ " => T.app

variable {s : Bool} {C M X Y U V : Closed} {D : Models} {W x y : Nat → Closed}
  {p q : Pos} {r : Rel} {e : Pos → Pos → Prop}

theorem datumName (a : ∀ i, Hit s C (W i) (x i) (y i)) (p : Pos) :
    Name s C W (.inl p) (datum C x y p) := by
  rcases p with ⟨i,_|_⟩
  · exact ⟨_,.data (a i),.refl⟩
  · exact ⟨_,.data (a i),(exchange .refl).symm⟩

def SlotsOnly (W : Nat → Closed) := ∀ i, ∃ a b, W i = enc a b

theorem inputName (d : SlotsOnly W) (s : Bool) (C : Closed) (p : Pos) :
    Name s C W (.inl p) (turn p.2 (W p.1)) := by
  obtain ⟨a,b,g⟩ := d p.1
  exact ⟨W p.1,by rw [g]; exact Names.self _ _ _ _,.refl⟩

theorem realizes (h : Exact D s C M W r) (a : ∀ i, Hit s C (W i) (x i) (y i))
    (d : SlotsOnly W) (p : Pos) : r (turn p.2 (W p.1)) (datum C x y p) :=
  (h (inputName d _ _ p) (datumName a p) false).mpr (fun _ _ => rfl)

theorem both (t : Theory r) (k : First C M) (h : Exact D s C M W r)
    (a : ∀ i, Hit s C (W i) (x i) (y i))
    (g : Name s C W (.inl q) Y) :
    r (decoded C x y p) (M ·ₗ Y) ↔ Agree D (.inl p) (.inl q) := by
  have f := h (datumName a p) g true
  have u := decode (x := x) (y := y) k p
  exact ⟨fun l => f.mp (t.chain (t.base u) l),fun l => t.chain (t.base u.symm) (f.mpr l)⟩

theorem labelsExact (t : Theory r) (k : First C M) (h : Exact D s C M W r)
    (a : ∀ i, Hit s C (W i) (x i) (y i)) (p q : Pos) :
    r (decoded C x y p) (decoded C x y q) ↔ Agree D (.inl p) (.inl q) := by
  have f := both (p := p) t k h a (datumName a q)
  have u := decode (x := x) (y := y) k q
  exact ⟨fun l => f.mp (t.chain l (t.base u.symm)),fun l => t.chain (f.mpr l) (t.base u)⟩

theorem withOneEquation (k : First C M) (h : Exact (ByClasses e) s C M W (Principal X Y))
    (co : Compatible e) (a : ∀ i, Hit s C (W i) (x i) (y i))
    (g : Guard s C W) (m : Unchanged (Principal X Y)) (p q : Pos) :
    (Principal X Y (datum C x y p) (datum C x y q) ↔ e p q) ∧
    (Principal X Y (decoded C x y p) (decoded C x y q) ↔ e p q) ∧
    (Kernel (Principal X Y) (raw x y p) (raw x y (rev p))
      (raw x y q) (raw x y (rev q)) ↔ p = q) :=
  ⟨(h (datumName a p) (datumName a q) false).trans (classes co _ _),
    (labelsExact (generated _) k h a p q).trans (classes co _ _),
    stays g a (generated _) m⟩

theorem noReflection (k : First C M) (h : Exact (ByClasses e) s C M W (Principal X Y))
    (co : Compatible e) (a : ∀ i, Hit s C (W i) (x i) (y i))
    (g : Guard s C W) (m : Unchanged (Principal X Y)) (rel : e p q) (ne : p ≠ q) :
    ¬ Reflects C (Principal X Y) := by
  intro u
  have t := withOneEquation k h co a g m p q
  have l := t.2.1.mpr rel
  rw [formula,formula C x y q] at l
  exact ne (t.2.2.mp (u _ _ _ _ l))

theorem labelsInBeta (k : Realizes 1 C) (g : Guard s C W)
    (a : ∀ i, Hit s C (W i) (x i) (y i)) (p q : Pos) :
    Beta (decoded C x y p) (decoded C x y q) ↔ p = q := by
  rw [formula,formula C x y q,k,← betaKernel]
  exact stays g a betaTheory (fun e => .base e)

theorem noBetaFix (k : Realizes 1 C) (g : Guard s C W)
    (a : ∀ i, Hit s C (W i) (x i) (y i)) (i : Nat) :
    ¬ Fixed L (out C (x i) (y i)) := by
  intro e
  have t := (labelsInBeta k g a (i,false) (i,true)).mp ((fixedIff .refl).mp e)
  exact Bool.false_ne_true (congrArg Prod.snd t)

end FrontierResearch.ScalarReturn.Trace
