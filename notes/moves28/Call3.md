# The constant function and its shifted child · Lean input

28 December 2026 · [Reproduction](rows-replay.md)

[Test history](moving.md) and [review](../../reviews/moves28/rows.md). Replayed separately from the combined theorem.

SHA-256 `3dbc7cc9e51ded06132f10f1fcbe6eb7b1c2342ae60c4c977285cd54276299b1`

```lean
import FrontierResearch.Factor
import FrontierResearch.Bohm

namespace FrontierResearch.MoveB

open T Factor Bohm
local infixl:70 " ·ₗ " => T.app

def pair {A : Type} (x y : T A) : T A := x ·ₗ y
def s (a t : Closed) : Closed := pair a t
def sigma (a g : Closed) : Closed :=
  lam (closedIn g ·ₗ (closedIn a ·ₗ var none))
def omega : Closed := Factor.omegaTerm
def K : Closed := ident
def I : Closed := point (lam (var none ·ₗ var none))

def gconst (c : Closed) : Closed := const c

theorem gconst_apply (c x : Closed) : Beta (gconst c ·ₗ x) c := by
  exact constApply c x

theorem sigma_const_apply (a c t : Closed) :
    Beta (sigma a (gconst c) ·ₗ t) c := by
  unfold sigma gconst
  apply Beta.trans Beta.root
  simp only [sub, closedSub, closedSelf, plug]
  exact constApply c _

theorem constant_call (a c t : Closed) :
    Beta (gconst c ·ₗ (s a t)) (gconst c ·ₗ t) := by
  exact (gconst_apply c (s a t)).trans (gconst_apply c t).symm

end FrontierResearch.MoveB

namespace FrontierResearch.MoveB

open T Factor Bohm
local infixl:70 " ·ₗ " => T.app

def liftC (z : Closed) : T (Option Empty) :=
  ren (some : Empty → Option Empty) z

theorem sigma_const (a c : Closed) : Beta (sigma a (gconst c)) (gconst c) := by
  unfold sigma gconst
  apply Beta.lam
  apply Beta.trans Beta.root
  have h : (closedIn c : T (Option Empty)) = liftC c := by
    have q : (Empty.elim : Empty → Option Empty) =
        (some : Empty → Option Empty) := by
      funext x
      cases x
    calc
      closedIn c = ren (Empty.elim : Empty → Option Empty) c := rfl
      _ = ren (some : Empty → Option Empty) c := congrArg (fun f => ren f c) q
      _ = liftC c := rfl
  have h2 : ren (Option.map Empty.elim) (liftC c) =
      (closedIn c : T (Option (Option Empty))) := by
    have q : (fun x : Empty =>
        Option.map Empty.elim ((some : Empty → Option Empty) x)) =
        (Empty.elim : Empty → Option (Option Empty)) := by
      funext x
      cases x
    calc
      ren (Option.map Empty.elim) (liftC c) =
          ren (Option.map Empty.elim) (ren (some : Empty → Option Empty) c) := by
            rfl
      _ = ren (fun x : Empty =>
          Option.map Empty.elim ((some : Empty → Option Empty) x)) c := by
            exact renRen c (some : Empty → Option Empty) (Option.map Empty.elim)
      _ = ren (Empty.elim : Empty → Option (Option Empty)) c := by rw [q]
      _ = closedIn c := rfl
  have e2 : sub (plug ((closedIn a : T (Option Empty)) ·ₗ var none))
        (ren (Option.map Empty.elim) (liftC c)) = liftC c := by
    calc
      _ = sub (plug ((closedIn a : T (Option Empty)) ·ₗ var none))
          (closedIn c : T (Option (Option Empty))) := by
            exact congrArg
              (fun z : T (Option (Option Empty)) =>
                sub (plug ((closedIn a : T (Option Empty)) ·ₗ var none)) z) h2
      _ = sub (plug ((closedIn a : T (Option Empty)) ·ₗ var none))
          (closedIn c) := rfl
      _ = closedIn c := closedSub c _
      _ = liftC c := h
  change Beta (sub (plug ((closedIn a : T (Option Empty)) ·ₗ var none))
      (ren (Option.map Empty.elim) (liftC c))) (liftC c)
  rw [e2]
  exact .refl

end FrontierResearch.MoveB

namespace FrontierResearch.MoveB

open T Factor Bohm
local infixl:70 " ·ₗ " => T.app

def omg : Closed := Factor.omegaTerm

def Hshape (L : Closed → Closed → Closed → Closed)
    (a U g : Closed) : Closed :=
  omg ·ₗ (g ·ₗ I) ·ₗ L a g (U ·ₗ sigma a g)

theorem Hshape_outer (L : Closed → Closed → Closed → Closed)
    (a U c : Closed) :
    Beta (Hshape L a U (gconst c))
      (omg ·ₗ c ·ₗ L a (gconst c) (U ·ₗ sigma a (gconst c))) := by
  unfold Hshape
  exact Beta.app
    (.app .refl (gconst_apply c I))
    .refl

theorem Hshape_constant (L : Closed → Closed → Closed → Closed)
    (a U c : Closed)
    (congrL : ∀ x y, Beta x y →
      Beta (L a (gconst c) x) (L a (gconst c) y)) :
    Beta (Hshape L a U (gconst c))
      (omg ·ₗ c ·ₗ L a (gconst c) (U ·ₗ gconst c)) := by
  apply Beta.trans (Hshape_outer L a U c)
  apply Beta.app .refl
  apply congrL
  apply Beta.app .refl
  exact sigma_const a c

end FrontierResearch.MoveB
```
