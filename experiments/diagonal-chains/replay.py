"""Finite controls for the chain argument. No finite lambda model assumed."""
from itertools import product
import json
import sys


def check(condition):
    if not condition:
        raise AssertionError


def lists():
    cases = 0
    for m in range(1, 7):
        for a, b, *p in product(range(3), repeat=m + 1):
            u, v = p + [b], [a] + p
            # The first open equation at the doubled left input and the
            # second at the doubled right input have to use the right charts.
            left, right = (v, v), (u, u)
            check(left[1] == v and left[0] + [b] == [a] + u)
            check(right[0] == u and [a] + right[1] == v + [b])
            # Reverse ordered Church pairs by interchanging 0 and 1.
            swap = (1, 0, 2)
            def flip(xs):
                return [swap[x] for x in xs[::-1]]
            check(flip([0] + p) == flip(p) + [1])
            check(flip(p + [1]) == [0] + flip(p))
            cases += 1
    return cases


def composition_control():
    # For the reflexive relations closed under these two unary maps,
    # intersect all that allow a path 0 -> 1. No lambda operations here.
    maps = ((0, 0, 2), (1, 2, 1))
    pairs = set(product(range(3), repeat=2))
    diagonal = {(i, i) for i in range(3)}
    varying = sorted(pairs - diagonal)
    common, count = pairs.copy(), 0
    for bits in product((False, True), repeat=len(varying)):
        r = diagonal | {e for e, on in zip(varying, bits) if on}
        if not any((0, j) in r and (j, 1) in r for j in range(3)):
            continue
        if any((f[i], f[j]) not in r for f in maps for i, j in r):
            continue
        common &= r
        count += 1
    check(common == pairs - {(0, 1), (1, 0)})
    check((0, 2) in common and (2, 1) in common and (0, 1) not in common)
    return count


def history():
    # Every self-map fixing 0,1 on a four-element set. Precompose both
    # arguments, allowing different positions in one finite history.
    maps = [(0, 1) + f for f in product(range(4), repeat=2)]
    cases = 0
    for f, g, last in product(maps, maps, range(4)):
        slots = (f[g[last]], g[last], last)
        hs = (tuple(f[g[i]] for i in range(4)), g, tuple(range(4)))
        for i, j in product(range(3), repeat=2):
            left = (hs[i][0], hs[j][last])
            right = (hs[i][last], hs[j][1])
            check(left == (0, slots[j]) and right == (slots[i], 1))
            cases += 1
    return cases


PROBE = r"""import FrontierResearch.Probes
open FrontierResearch T Factor BohmSeed BohmView Probes
namespace Pin
local infixl:70 " ·ₗ " => T.app

abbrev O := T (Option Empty)
def upC (x : Closed) : O := ren some x

theorem respects {x y : Closed} (h : Beta x y) : Beta (point x) (point y) := by
  have z : Beta (delta x) (delta y) := .lam (.app (weaken h some) .refl)
  exact .app z z

def body (r s : Closed) : Closed :=
  lam (upC r ·ₗ (upC s ·ₗ var none))

theorem unfold_body (r s u : Closed) : Beta (body r s ·ₗ u) (r ·ₗ (s ·ₗ u)) := by
  apply Beta.trans Beta.root
  simp only [sub,upC,cancel]
  exact .refl

theorem diagonal (a b t s E D : Closed)
    (la : Beta (E ·ₗ a ·ₗ t) a) (rb : Beta (E ·ₗ t ·ₗ b) b)
    (lb : Beta (D ·ₗ b ·ₗ s) b) (ra : Beta (D ·ₗ s ·ₗ a) a)
    (rt : Beta t (D ·ₗ s ·ₗ point (body (E ·ₗ a) (D ·ₗ s))))
    (rs : Beta s (point (body (E ·ₗ t) (D ·ₗ b)))) : Beta a b := by
  have x : Beta (point (body (E ·ₗ a) (D ·ₗ s))) a :=
    (pointFixed _).symm.trans ((unfold_body _ _ _).trans ((Beta.app .refl rt.symm).trans la))
  have y : Beta (point (body (E ·ₗ t) (D ·ₗ b))) b :=
    (pointFixed _).symm.trans ((unfold_body _ _ _).trans
      ((Beta.app .refl ((Beta.app .refl rs.symm).trans lb)).trans rb))
  have ta := rt.trans ((Beta.app .refl x).trans ra)
  have sb := rs.trans y
  apply Beta.trans x.symm
  refine Beta.trans (respects (Beta.lam (Beta.app ?_ (Beta.app ?_ .refl)))) y
  · exact weaken (Beta.app .refl ta.symm) some
  · exact weaken (Beta.app .refl sb) some

def Reach (a b x y : Closed) : Prop :=
  ∃ h, Beta (h ·ₗ a) x ∧ Beta (h ·ₗ b) y

def Change (a b t x y : Closed) : Prop :=
  ∃ C, Beta (C ·ₗ a ·ₗ t) x ∧ Beta (C ·ₗ t ·ₗ b) y

def map2 (g C : Closed) : Closed :=
  lam (lam (ren some (upC g) ·ₗ
    (ren some (upC C) ·ₗ var (some none) ·ₗ var none)))

theorem eval_map2 (g C a b : Closed) :
    Beta (map2 g C ·ₗ a ·ₗ b) (g ·ₗ (C ·ₗ a ·ₗ b)) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub,upC,up,subRen]
  apply Beta.trans Beta.root
  simp only [sub,subSub,cancel,plug,subId]
  exact .refl

theorem strict {a b x y : Closed}
    (miss : ¬ ∀ t, Change a b t a b)
    (all : ∀ t, Change a b t x y) :
    Reach a b x y ∧ ¬ Reach x y a b := by
  constructor
  · obtain ⟨C,h,k⟩ := all b
    let g := lam (upC C ·ₗ var none ·ₗ upC b)
    have ev (z : Closed) : Beta (g ·ₗ z) (C ·ₗ z ·ₗ b) := by
      apply Beta.trans Beta.root
      simp only [sub,upC,cancel]
      exact .refl
    exact ⟨g,(ev _).trans h,(ev _).trans k⟩
  · rintro ⟨g,h,k⟩
    apply miss
    intro t
    obtain ⟨C,l,r⟩ := all t
    exact ⟨map2 g C,(eval_map2 _ _ _ _).trans ((Beta.app .refl l).trans h),
      (eval_map2 _ _ _ _).trans ((Beta.app .refl r).trans k)⟩

#print axioms Pin.diagonal
#print axioms Pin.strict
end Pin"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(PROBE)
    elif len(sys.argv) == 1:
        print(json.dumps(dict(charts=lists(), compatible=composition_control(),
                              history=history()), sort_keys=True))
    else:
        raise SystemExit("expected no arguments or --stdin")
