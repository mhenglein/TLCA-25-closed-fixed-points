"""Controls for inert-fibres.md. Use --stdin to emit the conditional Lean test."""
from fractions import Fraction
from itertools import product
import json
from math import prod
import sys

LEAN = r"""import FrontierResearch.WeakHead
import FrontierResearch.Recurrence
namespace FrontierResearch.InertProbe
open T WeakHead Recurrence
variable {A : Type}
local infixl:70 " ◁ " => T.app

def ins (R : T A) : Option A → T (Option (Option A))
  | none => var (some none) ◁ var (some none) ◁
      (ren some (ren some R) ◁ var none)
  | some x => var (some (some x))
def half (e : T (Option A)) (R : T A) := lam (lam (sub (ins R) e))
def driver (e : T (Option A)) (R : T A) := half e R ◁ half e R
def mid (e : T (Option A)) (R : T A) :=
  sub (up (plug (half e R))) (sub (ins R) e)
def lab (e : T (Option A)) (x : T A) := sub (plug x) e

theorem first (e : T (Option A)) (R : T A) :
    Head (driver e R) (lam (mid e R)) := .root

theorem second (e : T (Option A)) (R t : T A) :
    Head (lam (mid e R) ◁ t) (lab e (driver e R ◁ (R ◁ t))) := by
  have k : sub (plug t) (mid e R) = lab e (driver e R ◁ (R ◁ t)) := by
    unfold mid lab
    rw [subSub, subSub]
    congr 1
    funext x
    cases x with
    | some a => rfl
    | none =>
      change _ = driver e R ◁ (R ◁ t)
      simp only [ins, sub, up, plug, cancel, driver]
      rw [subRen, subRen]
      change _ ◁ (sub var R ◁ t) = _
      rw [subId]
  rw [←k]
  exact .root

def Reflects (e : T (Option A)) : Prop :=
  ∀ x y v, Red (lab e x) v → Red (lab e y) v →
    ∃ w, nodes w < nodes v ∧ Red x w ∧ Red y w

def adv (R : T A) : Nat → T A → T A
  | 0, x => x
  | n+1, x => adv R n (R ◁ x)

theorem stop (e : T (Option A)) (R t v : T A)
    (outer : ∀ x, ∃ b, lab e x = lam b)
    (h : Red (driver e R ◁ t) v) :
    (∃ p q, v = p ◁ q ∧ Red t q) ∨
    ((∃ b, v = lam b) ∧ Red (lab e (driver e R ◁ (R ◁ t))) v) := by
  obtain ⟨_,a,b⟩ := WeakHead.factor h
  cases a with
  | refl => cases b with | app _ k => exact .inl ⟨_,_,rfl,k⟩
  | step j z =>
    cases j.det (.left (first e R))
    cases z with
    | refl => cases b with | app _ k => exact .inl ⟨_,_,rfl,k⟩
    | step k w =>
      cases k.det (second e R t)
      refine .inr ⟨?_,w.red.trans b.red⟩
      obtain ⟨u,hu⟩ := outer (driver e R ◁ (R ◁ t))
      rw [hu] at w
      cases w with
      | refl => cases b; exact ⟨_,rfl⟩
      | step l _ => cases l

theorem smaller (e : T (Option A)) (R : T A)
    (outer : ∀ x, ∃ b, lab e x = lam b) (peel : Reflects e)
    (t u v : T A) (l : Red (driver e R ◁ t) v) (r : Red (driver e R ◁ u) v) :
    ∃ n, Beta (adv R n t) (adv R n u) := by
  rcases stop e R t v outer l with ⟨_,_,eq,a⟩ | ⟨⟨_,eq⟩,a⟩ <;>
    rcases stop e R u v outer r with ⟨_,_,eq',b⟩ | ⟨⟨_,eq'⟩,b⟩
  · cases eq.symm.trans eq'
    exact ⟨0,a.sound.trans b.sound.symm⟩
  · cases eq.symm.trans eq'
  · cases eq.symm.trans eq'
  · obtain ⟨z,lt,x,y⟩ := peel _ _ _ a b
    obtain ⟨n,hit⟩ := smaller e R outer peel (R ◁ t) (R ◁ u) z x y
    exact ⟨n+1,hit⟩
termination_by nodes v

theorem roll (e : T (Option A)) (R t : T A) :
    Beta (driver e R ◁ t) (lam e ◁ (driver e R ◁ (R ◁ t))) :=
  (Head.left (x := t) (first e R)).par.sound.trans
    ((second e R t).par.sound.trans Beta.root.symm)

theorem exactTime (e : T (Option A)) (R : T A)
    (outer : ∀ x, ∃ b, lab e x = lam b) (peel : Reflects e) (t u : T A) :
    Beta (driver e R ◁ t) (driver e R ◁ u) ↔
    ∃ n, Beta (adv R n t) (adv R n u) := by
  constructor
  · intro h
    obtain ⟨v,l,r⟩ := churchRosser.mp h
    exact smaller e R outer peel t u v l r
  · rintro ⟨n,h⟩
    induction n generalizing t u with
    | zero => exact .app .refl h
    | succ n ih =>
      exact (roll e R t).trans ((Beta.app .refl (ih _ _ h)).trans (roll e R u).symm)
#print axioms exactTime
end FrontierResearch.InertProbe
"""


def finite_tables():
    """Exercise the common path on symbolic tokens after joining each print."""
    edges, rows = [], []
    for arity in range(1, 4):
        vectors = list(product((0, 1), repeat=arity))
        for table in product(range(2), repeat=len(vectors)):
            m, first = len(rows), len(edges)
            for v, x in zip(vectors, table, strict=True):
                edges.append(((0, x), (1, m, v)))
            rows.append((first, len(edges)))
    assert len({packet for _, packet in edges}) == len(edges)
    assert not ({packet for _, packet in edges} & {x for x, _ in edges})
    for first, end in rows:
        for chosen in range(first, end):
            token, goal = edges[chosen]
            # One child at every step. A back puts the old token at the root
            # and sends the printed auxiliary to the child.
            for h, (ordinary, packet) in enumerate(edges[:end]):
                if h == chosen:
                    assert token == ordinary
                    token = packet
            assert goal == token
    return dict(tables=len(rows), packet_leaves=len(edges))


def lower_bound(d, m):
    """At k=d*m, the norm bound implied by g(0)=0 and g(1/m)=1."""
    def cardinal(i, x):
        return prod((x-j) / Fraction(i-j) for j in range(d+1) if j != i)
    coeffs = [cardinal(i, Fraction(1, m)) for i in range(d+1)]
    for n in range(d+1):
        assert sum(c * Fraction(i)**n for i, c in enumerate(coeffs)) == Fraction(1, m)**n
    return str(1 / sum(abs(c) for c in coeffs[1:]))


def orbit_controls():
    count = 0
    for size in range(1, 6):
        domain = range(size)
        for f in product(domain, repeat=size):
            # The synchronous meeting kernel is the stationary kernel of
            # powers. A single step past stability cannot identify more.
            at = list(domain)
            for _ in domain:
                at = [f[x] for x in at]
            assert len(set(at)) == len(set(f[x] for x in at))
            count += 1
    return count


if __name__ == '__main__':
    if sys.argv[1:] == ['--stdin']:
        print(LEAN, end='')
    elif sys.argv[1:]:
        raise SystemExit('expected --stdin or no arguments')
    else:
        print(json.dumps(dict(forests=finite_tables(), transitions=orbit_controls(),
                              degree_bounds=[dict(d=d, groups=d*m, bound=lower_bound(d,m))
                                             for d in (1, 2, 4, 8)
                                             for m in (16, 1024)]), indent=2))
