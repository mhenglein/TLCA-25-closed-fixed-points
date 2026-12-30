# Firing.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Reset
open Word Tree
variable (z : Nat)
def Flat (w : Word) : Prop := ∀ l, Via w l z → l=[]
def Shut (s : Tree) : Prop := ∀ w b, ¬ Trace s (lam w b)

theorem flatPair {w b : Word} (l : Flat z w) (r : Flat z b) : Flat z (cat w b) :=
  fun i h => Or.elim h (l i) (r i)

theorem flatBracket {w : Word} (l : Flat z w) (absent : ¬ Via w [] z) (j : Bool) :
    Flat z (wrap j w) := by
  rintro _ ⟨i,_,h⟩
  exact (absent ((l i h) ▸ h)).elim

theorem flatPut {w : Word} {x : Tree} (p : Flat z w) (q : All (Flat z) x) :
    All (Flat z) (put w x) := by
  cases x with
  | v => exact flatPair z p q
  | lam | app => exact ⟨flatPair z p q.1,q.2⟩

theorem flatSub {x : Tree} {b : Word} (p : All (Flat z) x) (q : Flat z (wrap true b))
    (d : Nat) {t : Tree} (h : All (Flat z) t) :
    All (Flat z) (sub x b d t) := by
  induction t generalizing d with
  | v =>
    simp only [sub];split
    · exact flatPut z (flatPair z h q) (raiseAll _ _ p)
    · exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ l r => exact ⟨h.1,l _ h.2.1,r _ h.2.2⟩

variable {s : Tree}
theorem flatStep {x y : Tree} (r : Red (fun _ => True) x y)
    (shut : Shut s) (h : Tracked z s x) (init : All (Flat z) x) :
    All (Flat z) y := by
  induction r with
  | beta a b f x _ =>
    have off : ¬ Via b [] z := fun hv => shut b f (h.2.1.1 hv)
    have ww := flatBracket z init.2.1.1 off
    exact flatPut z (flatPair z init.1 (ww false)) (flatSub z init.2.2 (ww true) _ init.2.1.2)
  | left _ _ _ ih => exact ⟨init.1,ih h.2.1 init.2.1,init.2.2⟩
  | right _ _ _ ih => exact ⟨init.1,init.2.1,ih h.2.2 init.2.2⟩
  | under _ _ ih => exact ⟨init.1,ih h.2 init.2⟩

theorem flatStar {x y : Tree} (r : Star (fun _ => True) x y)
    (shut : Shut s) (h : Tracked z s x) (init : All (Flat z) x) :
    All (Flat z) y := by
  induction r with
  | refl => exact init
  | snoc p q ih => exact flatStep z q shut (directSource z s p h) ih

open FrontierResearch in
theorem nestedNeedsLambda {x y : Tree} (r : Star (fun _ => True) x y)
    (h : Tracked z s x) (init : All (Flat z) x) (found : ¬ All (Flat z) y) :
    ∃ (src : Nat → Closed) (b : T (Option Empty)),
      FrontierResearch.Red (DirectMeaning.read src s) (T.lam b) := by
  apply Classical.byContradiction
  intro fail
  apply found
  apply flatStar z r (s := s) _ h init
  intro w f tr
  obtain ⟨src,red⟩ := DirectMeaning.realize tr (fun _ => (T.lam (T.var none) : Closed))
  exact fail ⟨src,_,red⟩
#print axioms nestedNeedsLambda
end Reset

```
