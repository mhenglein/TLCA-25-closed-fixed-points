"""Local checks for binder-return. No inequality test by a search bound."""
from pathlib import Path
import json
import runpy
import sys


def controls():
    root = Path(__file__).resolve().parents[2]
    ops = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
    app, lam, head, need, I, omega, one, walk, redex = (
        ops[k] for k in "app lam head need I omega one walk redex".split())
    lift = ops["old"]["lift"]

    def closed(t, depth=0):
        if isinstance(t, int):
            return t < depth
        return all(closed(c, depth + (len(t) == 1)) for c in t)

    def numeral(n):
        t = 0
        for _ in range(n):
            t = app(1, t)
        return lam(2, t)

    # Always-fail version of the controller on one counter. The successor
    # expression is already normal in the bound counter before substitution.
    b = lam(3, app(1, I, 1, 0, 2))
    succ = lam(2, app(1, app(3, 1, 0)))
    c = lam(4, app(0, 0, 2, succ))

    def stage(n):
        return app(b, b, c, numeral(n))

    def transition(t):
        t = head(t, 7)
        t = one(t, (1, 0, 0, 1, 0))
        return one(t, (1, 0, 0, 1))

    prefixes = {app(b, b), app(b, b, c)}
    for n in range(8):
        t = stage(n)
        need(closed(t), "closed stage")
        need([p for p, q in walk(t) if redex(q)] == [(0, 0)], "redex")
        for p, q in walk(t):
            if not p or not closed(q):
                continue
            if q in prefixes:
                need(len(head(q, 1 + (q == app(b, b, c)))) == 1, "prefix")
            else:
                need(len(q) == 1, "other proper closed subterm")
        need(transition(t) == stage(n + 1), "stage")

    def dup(w):
        # Two copies under a fresh binder, plus a discarded occurrence.
        w = lift(w, 1)
        return lam(1, app(0, w, app(0, w)))

    def discard(w):
        return app(lam(1, lift(dup(w), 1)), w)

    t = stage(0)
    left = lam(1, discard(0))
    right = lam(1, discard(app(t, app(omega, 0))))
    for v in (I, omega, app(omega, I), app(t, omega)):
        u = app(omega, app(t, v))
        # A call on the right is inside the operand of a call on the left.
        join = dup(app(t, u))
        need(head(app(left, app(t, u)), 2) == join, "left join")
        need(head(app(right, app(t, v)), 2) == join, "right join")
        # Abstract just the two groups of operators.
        d = lam(2, dup(app(1, app(omega, app(0, v)))))
        need(head(app(d, 0, t), 2) == head(app(left, app(0, u)), 2),
             "open first arm")
        need(head(app(d, t, 0), 2) == head(app(right, app(0, v)), 2),
             "open second arm")
        need(head(app(d, stage(1), stage(2)), 2) ==
             dup(app(transition(t), app(omega, app(transition(transition(t)), v)))),
             "independent advances")
    return {"stages": 8, "nested_pairs": 4, "open_arms": 8}


probe = r"""import FrontierResearch.Probes
open FrontierResearch T Factor BohmSeed BohmView Probes
namespace Twin
local infixl:70 " ·ₗ " => T.app

abbrev O := T (Option Empty)
def upC (x : Closed) : O := ren some x

theorem respects {x y : Closed} (h : Beta x y) : Beta (point x) (point y) := by
  have z : Beta (delta x) (delta y) := .lam (.app (weaken h some) .refl)
  exact .app z z

theorem subK {A B : Type} (s : A → T B) (q : T A) :
    sub s (const q) = const (sub s q) := by
  rw [const,sub,shift]
  rfl

def rule (a D P Q : Closed) : Closed :=
  lam (upC P ·ₗ (upC D ·ₗ upC (const a) ·ₗ const (upC Q ·ₗ var none)))

def waitValue (a D P Q : Closed) : Closed := const (Q ·ₗ point (rule a D P Q))

def driver (P R Q : Closed) : Closed :=
  lam (upC P ·ₗ (upC R ·ₗ (upC Q ·ₗ var none)))

structure Arms (D t L R u v : Closed) : Prop where
  first : ∀ X : Closed, Beta (D ·ₗ X ·ₗ t) (L ·ₗ (X ·ₗ u))
  second : ∀ Z : O, Beta (upC D ·ₗ upC t ·ₗ Z) (upC R ·ₗ (Z ·ₗ upC v))

theorem diagonal {a D P Q t L R u v : Closed}
    (l : Fixed L a) (p : Fixed P a) (q : Fixed Q a)
    (w : Arms D t L R u v) (e : Beta t (waitValue a D P Q)) :
    Beta a (point (driver P R Q)) := by
  have m : Beta (point (rule a D P Q)) a := by
    apply Beta.trans (pointFixed _).symm
    apply Beta.trans Beta.root
    simp only [sub,subK,upC,cancel]
    apply Beta.trans (Beta.app .refl (Beta.app .refl e.symm))
    exact (Beta.app .refl ((w.first _).trans
      ((Beta.app .refl (constApply _ _)).trans l))).trans p
  have tk : Beta t (const a) := e.trans (constCongr ((Beta.app .refl m).trans q))
  apply Beta.trans m.symm
  apply respects
  apply Beta.lam
  apply Beta.app .refl
  apply Beta.trans (Beta.app (Beta.app .refl (weaken tk.symm some)) .refl)
  exact (w.second _).trans (.app .refl (constApply _ _))

def reaches (a b : Closed) : Prop :=
  ∀ R, Fixed R b → ∃ S, Fixed S a ∧ Beta (point (driver ident R S)) b


structure Gate (a b : Closed) : Prop where
  test : ∀ R, Fixed R b → ∃ P Q, Fixed P a ∧ Fixed Q a ∧
    ¬ Beta a (point (driver P R Q))

theorem direction {a b : Closed} (ne : ¬ Beta a b) : Gate a b ∨ Gate b a := by
  by_cases h : reaches a b
  · left
    constructor
    intro R r
    obtain ⟨S, s, e⟩ := h R r
    exact ⟨ident,S,identFixed _,s,fun x => ne (x.trans e)⟩
  · right
    unfold reaches at h
    obtain ⟨P, failure⟩ := Classical.not_forall.mp h
    have p : Fixed P b := Classical.byContradiction fun no =>
      failure (fun yes => False.elim (no yes))
    constructor
    intro R r
    refine ⟨P,ident,p,identFixed _,fun eq => failure (fun _ => ⟨R, r, ?_⟩)⟩
    refine Beta.trans (respects (Beta.lam ?_)) eq.symm
    exact Beta.trans Beta.root (.app .refl (.app .refl (Beta.symm Beta.root)))

#print axioms Twin.direction

theorem incompatible {a b D E t s L R M N u v p q : Closed}
    (l : Fixed L a) (r : Fixed R b) (m : Fixed M b) (n : Fixed N a)
    (w : Arms D t L R u v) (z : Arms E s M N p q)
    (e : Beta t (waitValue a D ident N)) (f : Beta s (waitValue b E R ident)) :
    Beta a b := by
  have x := diagonal l (identFixed _) n w e
  have y := diagonal m r (identFixed _) z f
  apply Beta.trans x
  refine Beta.trans (respects (Beta.lam ?_)) y.symm
  exact Beta.trans Beta.root (.app .refl (.app .refl (Beta.symm Beta.root)))

def Separated (a b T0 : Closed) : Prop :=
  ∀ {L R u v : Closed}, Fixed L a → Fixed R b →
    Beta (L ·ₗ (T0 ·ₗ u)) (R ·ₗ (T0 ·ₗ v)) → Beta u v

theorem exclusive {a b T0 u v : Closed}
    (s : Separated a b T0) (ne : ¬ Beta u v)
    (P C : Closed) (kill : ∀ z, Beta (P ·ₗ (z ·ₗ u)) (P ·ₗ (z ·ₗ v)))
    (fixedA : Beta (C ·ₗ (P ·ₗ a)) a) (fixedB : Beta (C ·ₗ (P ·ₗ b)) b) :
    False := by
  let L := lam (upC C ·ₗ (upC P ·ₗ var none))
  have ev (t : Closed) : Beta (L ·ₗ t) (C ·ₗ (P ·ₗ t)) := by
    apply Beta.trans Beta.root
    simp only [sub,upC,cancel]
    exact .refl
  exact ne (s ((ev _).trans fixedA) ((ev _).trans fixedB)
    ((ev _).trans ((Beta.app .refl (kill _)).trans (ev _).symm)))

#print axioms Twin.incompatible
#print axioms Twin.exclusive
end Twin
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(probe)
    elif sys.argv[1:]:
        raise SystemExit("only --stdin is supported")
    else:
        print(json.dumps(controls(), sort_keys=True))
