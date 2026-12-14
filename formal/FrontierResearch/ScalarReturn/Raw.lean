import FrontierResearch.ScalarReturn.Stop

/-! A raw equality in the larger theory would survive the chosen specialization. Only the equal-bit colors are needed. -/
namespace FrontierResearch.ScalarReturn.Raw
open T Factor Slots Projection SwapLabels RawChange RawChange.Ground RawChange.Colors
open RawChange.Patterns RawChange.Single _root_.FrontierResearch.ScalarReturn.Stream Names
local infixl:70 " ·ₗ " => T.app

variable {C X Y x y u v : Closed} {s i : Bool} {r : Rel}

theorem plain (k : Realizes 1 C) (h : Hit s C X x y)
    (e : Beta X (color C false false)) : Beta x y := by
  have t := (k _ _ _ _).mp (close e (h false false (.inr rfl)))
  rcases t with p | p | ⟨j,_,p⟩
  · exact p.1.trans p.2.symm
  · exact p.1
  · change SwapPair j (witness 0) (witness 0) at p
    rcases p with p|p <;> have a := witnessDistinct _ _ p.1 <;>
      have b := witnessDistinct _ _ p.2 <;> omega

theorem pair (k : Realizes 1 C) (h : Hit s C X x y)
    (e : Beta X (color C true true)) : Special Beta x y := by
  have t := (k _ _ _ _).mp (close e (h true true (.inr rfl)))
  rcases t with p | p | ⟨j,p,_⟩
  · exact .inl p
  · exact (witnessNe (i := 0) (j := 1) (by decide) p.2).elim
  · have a : j = 0 := Fin.ext (by omega)
    subst j
    exact p

theorem different (t : Special Wide x y) : ¬ Wide x y := by
  intro h
  rcases t with ⟨l,q⟩|⟨l,q⟩
  · exact witnessNe (i := 0) (j := 1) (by decide)
      (Stream.normal (.chain (.flip l) (.chain h q)))
  · exact witnessNe (i := 1) (j := 0) (by decide)
      (Stream.normal (.chain (.flip l) (.chain h q)))

theorem noDiagonal (k : Realizes 1 C) (h : Hit s C X x y)
    (e : Beta X (color C true true)) : ¬ Wide x y := by
  apply different
  rcases pair k h e with ⟨p,q⟩|⟨p,q⟩
  · exact .inl ⟨.base p,.base q⟩
  · exact .inr ⟨.base p,.base q⟩

theorem noSpecial (k : Realizes 1 C) (h : Hit s C X x y)
    (e : Beta X (color C false false)) : ¬ Special Wide x y :=
  fun t => different t (.base (plain k h e))

theorem across (k : Realizes 1 C) (h : Hit s C X x y) (g : Hit s C Y u v)
    (e : Beta X (color C true true)) (d : Beta Y (color C false false)) :
    ¬ Kernel Wide x y u v := by
  rintro (t|t|t)
  · exact noDiagonal k h e (.chain t.1 (.chain (.base (plain k g d)) (.flip t.2)))
  · exact noDiagonal k h e t.1
  · exact noSpecial k g d t.2

theorem acrossRev (k : Realizes 1 C) (h : Hit s C X x y) (g : Hit s C Y u v)
    (e : Beta X (color C true true)) (d : Beta Y (color C false false)) :
    ¬ Kernel Wide x y v u := by
  rintro (t|t|t)
  · exact noDiagonal k h e (.chain t.1 (.chain (.base (plain k g d).symm) (.flip t.2)))
  · exact noDiagonal k h e t.1
  · exact different t.2 (.base (plain k g d).symm)

/-- No relation is asserted between different answers at one position. -/
structure Guard (s : Bool) (C : Closed) (W : Nat → Closed) : Prop where
  good : ∀ {i x y}, Hit s C (W i) x y → ¬ Wide x y ∧ ¬ Special Wide x y
  cross : ∀ {i j x y u v}, i ≠ j → Hit s C (W i) x y → Hit s C (W j) u v →
    ¬ Kernel Wide x y u v ∧ ¬ Kernel Wide x y v u

def Unchanged (r : Rel) := ∀ {x y}, r x y → Wide x y
theorem liftSpecial (m : Unchanged r) (h : Special r x y) : Special Wide x y :=
  h.imp (fun t => ⟨m t.1,m t.2⟩) (fun t => ⟨m t.1,m t.2⟩)

theorem liftKernel (m : Unchanged r) (h : Kernel r x y u v) : Kernel Wide x y u v :=
  h.imp (fun t => ⟨m t.1,m t.2⟩) (Or.imp (fun t => ⟨m t.1,m t.2⟩)
    (fun t => ⟨liftSpecial m t.1,liftSpecial m t.2⟩))

theorem stays {W x y : Nat → Closed} {p q : Pos} (g : Guard s C W)
    (h : ∀ i, Hit s C (W i) (x i) (y i)) (t : Theory r) (m : Unchanged r) :
    Kernel r (raw x y p) (raw x y (rev p)) (raw x y q) (raw x y (rev q)) ↔ p = q := by
  refine ⟨fun a => ?_,fun e => by subst q; exact .inl ⟨hold t _,hold t _⟩⟩
  have b := liftKernel m a
  have changeOrder {a b u v : Closed} (e : Kernel Wide a b u v) :
      Kernel Wide b a v u := by
    rcases e with j|j|j
    · exact .inl j.symm
    · exact .inr (.inl ⟨.flip j.1,.flip j.2⟩)
    · have flip {a b} (r : Special Wide a b) : Special Wide b a :=
        (r.imp And.symm And.symm).symm
      exact .inr (.inr ⟨flip j.1,flip j.2⟩)
  have off {i j} (e : Kernel Wide (x i) (y i) (x j) (y j)) : i = j :=
    Classical.byContradiction fun ne => (g.cross ne (h i) (h j)).1 e
  have other {i j} (e : Kernel Wide (x i) (y i) (y j) (x j)) : False := by
    by_cases l : i = j
    · subst j
      rcases e with z|z|z
      · exact (g.good (h i)).1 z.1
      · exact (g.good (h i)).1 z.1
      · exact (g.good (h i)).2 z.1
    · exact (g.cross l (h i) (h j)).2 e
  rcases p with ⟨i,_|_⟩ <;> rcases q with ⟨j,_|_⟩
  · exact Prod.ext (off (i := i) (j := j) b) rfl
  · exact (other (i := i) (j := j) b).elim
  · exact (other (i := i) (j := j) (changeOrder b)).elim
  · exact Prod.ext (off (i := i) (j := j) (changeOrder b)) rfl

end FrontierResearch.ScalarReturn.Raw
