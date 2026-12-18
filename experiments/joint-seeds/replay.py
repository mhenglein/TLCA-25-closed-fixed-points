"""Check finite pure-beta examples and emit the separate Lean stdin tests."""

from itertools import product
import json
from pathlib import Path
import runpy
import sys

core = runpy.run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent/control.py"))
app, lam, run, check = (core[k] for k in ("app", "lam", "run", "check"))
I, omega, tag = (core[k] for k in ("I", "omega", "tag"))


def triple(x, y, z):
    # All inputs closed.
    return lam(1, app(0, x, y, z))


def controls():
    p, q = lam(3, 2), lam(3, 1)
    d = tag(1)
    r = lam(3, app(0, app(1, 1, app(2, p)), app(1, 1, app(2, q)), app(2, p)))
    v = lam(3, app(0, app(2, 2, I, r, d)))
    b = app(v, v, I, r, d)
    a1, a2 = app(b, p), app(b, q)
    lead = ((0, 0, 0), (0, 0), (0,), (0,), ())
    check(run(b, *lead) == triple(app(omega, a1), app(omega, a2), a1))
    steps = tuple((0,) + s for s in lead) + ((), (0, 0), (0,), ())
    for a in a1, a2:
        check(run(a, *steps) == app(omega, a))

    # The two arguments of the outer Θ agree before replay and differ after.
    # These are beta steps only. We do not implement the paper's pi relation.
    left = lam(1, app(0, lam(1, app(0, 1))))
    right = lam(1, app(0, left))
    theta = app(left, right)
    orbit = (theta, run(theta, ()), run(theta, (), ()))
    check(len(set(orbit)) == 3 and run(orbit[2], ()) == theta)
    n = lam(1, app(theta, 0, omega))
    arg = app(theta, I, omega)
    before = app(theta, app(n, I), arg)
    after = app(theta, app(I, I), arg)
    check(run(before, (0, 1)) == app(theta, arg, arg))
    check(run(after, (0, 1)) == app(theta, I, arg))

    # Test sign and pin propagation, including empty valley arms.
    words = crossings = 0
    for k in range(13):
        for w in product([1, -1], repeat=k):
            words += 1
            swaps = 0
            signed = [(i, "u" if s == 1 else "v") for i, s in enumerate(w)]
            while True:
                for j in range(k - 1):
                    if (signed[j][1], signed[j+1][1]) == ("u", "v"):
                        signed[j], signed[j+1] = signed[j+1], signed[j]
                        swaps += 1
                        break
                else:
                    break
            check([i for i, _ in signed] == sorted(range(k), key=w.__getitem__))
            check(swaps == sum(w[i] > w[j] for i in range(k) for j in range(i+1, k)))
            crossings += swaps
    return {"triple_steps": len(lead), "projection_steps_each": len(steps),
            "theta_period": len(orbit), "sign_words": words, "crossings": crossings}


LEAN = r"""import FrontierResearch.RawChange.Ground
import FrontierResearch.Data
import FrontierResearch.Stages
namespace FrontierResearch.JointSeeds
open T Data Data.E RawChange.Ground
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap

def body (N a b : Closed) : E :=
  c N ⬝ c a ⬝ (c N ⬝ (c N ⬝ v 2 ⬝ c b) ⬝ (c N ⬝ v 0 ⬝ v 1))
def recOp (N a b : Closed) := fn2 (bindE (body N a b))
def Z (N a b t s : Closed) := Stages.Y ·ₗ (recOp N a b ·ₗ t ·ₗ s)

theorem unfoldZ (N a b t s : Closed) :
    Beta (Z N a b t s)
      (N ·ₗ a ·ₗ (N ·ₗ (N ·ₗ t ·ₗ b) ·ₗ (N ·ₗ Z N a b t s ·ₗ s))) := by
  let e := body N a b
  have step (z : Closed) : Beta (recOp N a b ·ₗ t ·ₗ s ·ₗ z)
      (value (consEnv z (consEnv s (consEnv t base))) e) :=
    (Beta.app (use2 _ _ _) .refl).trans (bindApply _ _ _)
  exact (Stages.fixedUnroll _).red.sound.trans (step (Z N a b t s))

theorem collapse {r : Rel} (k : Theory r) (N a b : Closed)
    (diag : ∀ x, r (N ·ₗ x ·ₗ x) b) (off : r (N ·ₗ a ·ₗ b) a) : r a b := by
  let g := c Stages.Y
  let m := c (recOp N a b)
  let P := fn (g ⬝ (m ⬝ v 0 ⬝ c b))
  let Q := fn (g ⬝ (m ⬝ c a ⬝ v 0))
  let p := point P
  let q := point Q
  have hp : Beta p (Z N a b p b) := (pointFixed P).symm.trans (use1 _ _)
  have hq : Beta q (Z N a b a q) := (pointFixed Q).symm.trans (use1 _ _)
  have pa : r p a := by
    refine k.chain (k.base (hp.trans (unfoldZ N a b p b))) ?_
    have l : r (N ·ₗ Z N a b p b ·ₗ b) (N ·ₗ p ·ₗ b) :=
      k.base (.app (.app .refl hp.symm) .refl)
    exact k.chain (context k _ (k.chain (context k _ l) (diag _))) off
  have qb : r q b := by
    refine k.chain (k.base (hq.trans (unfoldZ N a b a q))) ?_
    have l : r (N ·ₗ Z N a b a q ·ₗ q) b :=
      k.chain (k.base (.app (.app .refl hq.symm) .refl)) (diag q)
    have inner := k.chain (k.apply (context k N off) l) off
    exact k.chain (context k _ inner) (diag a)
  have mid : r (Z N a b p b) (Z N a b a q) :=
    context k Stages.Y (k.apply (context k _ pa) (k.flip qb))
  exact k.chain (k.flip pa) (k.chain (along k mid hp.symm hq.symm) qb)

theorem subtractive {r : Rel} (k : Theory r) (N b : Closed)
    (diag : ∀ x, r (N ·ₗ x ·ₗ x) b) (zero : ∀ x, r (N ·ₗ x ·ₗ b) x) :
    ∀ x y, r x y :=
  fun x y => k.chain (collapse k N x b diag (zero x)) (k.flip (collapse k N y b diag (zero y)))

#print axioms collapse
#print axioms subtractive

def AtPin (a b u x y : Closed) : Prop :=
  ∃ e : Closed, Beta (e ·ₗ a ·ₗ b) x ∧ Beta (e ·ₗ u ·ₗ u) y
def Kpin (a b x y : Closed) := ∀ u, AtPin a b u x y
def SwapAt (a b h : Closed) := Beta (h ·ₗ a) b ∧ Beta (h ·ₗ b) a

-- One lifted equality at the pin a, with g representing a power of F.
theorem backward (a b x e g L P : Closed) (ga : Beta (g ·ₗ a) a)
    (ea : Beta (e ·ₗ a ·ₗ b) x)
    (left : ∀ s t, Beta (L ·ₗ s ·ₗ t ·ₗ b) (e ·ₗ s ·ₗ t))
    (right : ∀ z, Beta (L ·ₗ a ·ₗ a ·ₗ z) (P ·ₗ (g ·ₗ z))) :
    ∃ H : Closed, Beta (H ·ₗ b) x ∧ Beta (H ·ₗ a) (P ·ₗ a) := by
  let B := c L ⬝ c a ⬝ v 0 ⬝ v 0
  exact ⟨fn B, (use1 B b).trans ((left a b).trans ea),
    (use1 B a).trans ((right a).trans (.app .refl ga))⟩


theorem mergeTwo (a b x z s w e v₂ f g L M h G : Closed)
    (ga : Beta (g ·ₗ a) a) (ha : Beta (h ·ₗ a) b)
    (swap : SwapAt a b G)
    (reply : Beta (G ·ₗ s) w)
    (defw : Beta (f ·ₗ (h ·ₗ (g ·ₗ s))) w)
    (ea : Beta (e ·ₗ a ·ₗ b) x)
    (L₁ : ∀ u v, Beta (L ·ₗ u ·ₗ v ·ₗ b) (e ·ₗ u ·ₗ v))
    (M₁ : ∀ u v t, Beta (M ·ₗ u ·ₗ v ·ₗ b ·ₗ t) (L ·ₗ u ·ₗ v ·ₗ t))
    (M₂ : ∀ u t, Beta (M ·ₗ w ·ₗ w ·ₗ u ·ₗ t)
      (v₂ ·ₗ (f ·ₗ (h ·ₗ (g ·ₗ u))) ·ₗ (f ·ₗ t)))
    (vz : Beta (v₂ ·ₗ w ·ₗ w) z) :
    AtPin a b s x z := by
  let C := c M ⬝ (c G ⬝ v 0) ⬝ (c G ⬝ v 1) ⬝ v 0 ⬝ (c h ⬝ (c g ⬝ v 1))
  have last : Beta (h ·ₗ (g ·ₗ a)) b := (Beta.app .refl ga).trans ha
  refine ⟨fn2 C, (use2 C a b).trans ?_, (use2 C s s).trans ?_⟩
  · refine (Beta.app (.app (.app (.app .refl swap.2) swap.1) .refl) last).trans ?_
    exact (M₁ a b b).trans ((L₁ a b).trans ea)
  · refine (Beta.app (.app (.app (.app .refl reply) reply) .refl) .refl).trans ?_
    exact (M₂ s (h ·ₗ (g ·ₗ s))).trans ((Beta.app (.app .refl defw) defw).trans vz)

theorem cross (a b x z u w P Q M : Closed)
    (px : Beta (P ·ₗ a ·ₗ b) x) (qz : Beta (Q ·ₗ a ·ₗ b) z)
    (m₁ : ∀ s t, Beta (M ·ₗ s ·ₗ t ·ₗ w ·ₗ w) (P ·ₗ s ·ₗ t))
    (m₂ : ∀ s t, Beta (M ·ₗ u ·ₗ u ·ₗ s ·ₗ t) (Q ·ₗ s ·ₗ t)) :
    ∃ y : Closed, AtPin a b w y x ∧ AtPin a b u y z := by
  let L := c M ⬝ c a ⬝ c b ⬝ v 1 ⬝ v 0
  let R := c M ⬝ v 1 ⬝ v 0 ⬝ c a ⬝ c b
  exact ⟨M ·ₗ a ·ₗ b ·ₗ a ·ₗ b,
    ⟨fn2 L, use2 L a b, (use2 L w w).trans ((m₁ a b).trans px)⟩,
    ⟨fn2 R, use2 R a b, (use2 R u u).trans ((m₂ a b).trans qz)⟩⟩

#print axioms mergeTwo
#print axioms cross

theorem shorten (a b : Closed) (q : Kpin a b a b) (r : Closed) :
    ∃ C : Closed, Beta (C ·ₗ a ·ₗ r) a ∧ Beta (C ·ₗ r ·ₗ b) b := by
  obtain ⟨E₁, L₁, R₁⟩ := q r
  obtain ⟨E₂, L₂, R₂⟩ := q (E₁ ·ₗ r ·ₗ b)
  let C := c E₂ ⬝ (c E₁ ⬝ v 1 ⬝ c b) ⬝ (c E₁ ⬝ c r ⬝ v 0)
  exact ⟨fn2 C, (use2 C a r).trans ((Beta.app (.app .refl L₁) R₁).trans L₂),
    (use2 C r b).trans R₂⟩


theorem bothWays {R : Rel}
    (refl : ∀ t, R t t) (ap : ∀ {f g x y}, R f g → R x y → R (f ·ₗ x) (g ·ₗ y))
    (transport : ∀ {x y x₁ y₁}, R x y → Beta x x₁ → Beta y y₁ → R x₁ y₁)
    {a b c w x y : Closed} (aw : R a w) (bw : R b w) (ca : R c a) (cb : R c b)
    (fw : AtPin a b w x y) (bc : AtPin a b c x y) : R x y ∧ R y x := by
  obtain ⟨P, p₁, p₂⟩ := fw
  obtain ⟨Q, q₁, q₂⟩ := bc
  exact ⟨transport (ap (ap (refl P) aw) bw) p₁ p₂,
    transport (ap (ap (refl Q) ca) cb) q₂ q₁⟩

#print axioms backward
#print axioms shorten
#print axioms bothWays
end FrontierResearch.JointSeeds"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif not sys.argv[1:]:
        print(json.dumps(controls(), sort_keys=True))
    else:
        raise SystemExit("expected no arguments or --stdin")
