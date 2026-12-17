"""Beta controls for a single unconditional link. Not the proof enumerator."""

from functools import cache
import json
from pathlib import Path
from runpy import run_path
import sys


beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs" / "trace.py"))
var, lam, app, get, at, run, pair, I, K, omega = (
    beta[name] for name in "var lam app get at run pair I L omega".split()
)
Om = app(omega, omega)
u, a, b, k, y, z = map(var, "u a b k y z".split())
names = "q f g j l w"
spine = lam("h", app(var("h"), I))


def base(d, index, key=None):
    args = (*d, a, index) if key is None else (*d, a, index, key)
    i = 1 if key is None else 3
    return app(d[i], *args), app(d[i+1], *args)


def field(d, old, key=None):
    front, tail = base(d, spine, key)
    return lam("a", app(front, app(a, old), tail))


def driver(d, key, arg):
    return app(d[0], *d, key, arg)


def install():
    d = tuple(map(var, names.split()))
    call = driver(d, y, z)
    out = [lam(names+" y z", pair(field(d, call), field(d, call, y)))]
    om = app(d[-1], d[-1])
    printed = driver(d, field(d, om), app(om, I))
    for key in [None, b]:
        f, g = base(d, k, key)
        h, w = base(d, lam("h", app(k, var("h"), I)), key)

        def payload(value):
            if key is not None:
                return pair(key, I)
            return app(k, I, lam("c r", app(var("r"), value, I)), k, K)

        pars = names + (" a k" if key is None else " a k b")
        out.append(lam(pars+" y z", app(f, app(a, payload(printed)), app(app(h, y, w), z))))
        out.append(lam(pars, app(app(h, app(a, payload(om)), w), g)))
    out.append(omega)
    assert len(out) == 6 and all(q.normal and not q.free for q in out)
    return out


d = install()
B = field(d, Om)
tag = app(Om, I)
groot = "dlrr"
gchild = "drllrr"
jroot = "drdllr"
jtail = "drdrr"
jold = "drdlrr"


def Q(q):
    return driver(d, q, tag)


def H(q):
    return field(d, Q(q))


def iterate(f, count, q):
    for _ in range(count):
        q = f(q)
    return q


# N0 I C N0 K -> I I C N0 K -> I C N0 K -> C N0 K ->* printed
front = [("d", 10), (groot, 7)]
back = [("dr", 8), (gchild, 7)]
register = groot + "lr"


def path(n, opening):
    return [(register*i + pos, length) for i in range(n) for pos, length in opening]


@cache
def common(n):
    if n == 0:
        return B
    # Before the Q slot is opened it contains a literal copy of the prior key.
    m = run(B, front)
    return at(m, register, lambda _: common(n-1))


def test(L, j):
    nxt = lambda q: iterate(H, L, q)
    r = var("r")
    op = lam("r y z", pair(field(d, app(r, r, y, z)), field(d, app(r, r, nxt(y), z), y)))

    def Z(q):
        return app(op, op, q, app(Om, K))

    c = common(L*j)
    w = iterate(H, L*j, B)
    assert run(B, path(L*j, front)) is c is run(w, path(L*j, back))
    assert run(Q(w), [("", 8)]) is pair(H(w), field(d, Q(w), w))
    assert run(Z(w), [("", 3)]) is pair(field(d, Z(w)), field(d, Z(nxt(w)), w))
    layer = run(Z(c), [("", 3)])
    assert get(layer, jroot) is c is get(layer, jtail)
    assert get(layer, jold) is Z(nxt(c))
    # The two sides of the projected split agree at Z of the next common key.
    child = run(layer, [(jold+"lr"+p, m) for p, m in path(L, back)])
    target = Z(common(L*(j+1)))
    assert get(child, jold) is target
    assert run(Z(B), [("lr"+p, m) for p, m in path(L*(j+1), front)]) is target
    assert get(child, jroot) is c
    # Replay the initial steps on the guarded raw payload at several indices.
    index = lam("h", app(var("h"), *([I]*(L*j+1))))
    f, g = base(d, index)
    term = lam("a", app(f, app(a, Om), g))
    token = get(run(term, [("d", 10)]), groot)
    assert token.y is K
    assert run(token, [("", L*j+7)]) is Q(B)


def swap():
    def numeral(mark):
        return lam("h", app(var("h"), mark))

    def triple(x, y, third):
        return lam("h", app(var("h"), x, y, third))

    # Rename only the inner identity binders to keep track of both operands.
    v = var("v")
    maker = lam("u v", triple(u, v, app(v, app(u, I))))
    i0, i1 = [lam(t, var(t)) for t in ["i0", "i1"]]
    n0, n1 = numeral(i0), numeral(i1)
    data = run(app(maker, n0, n1), [("", 2)])
    prefix = run(data, [("drr", 2), ("dr", 1)])
    assert get(prefix, "dr") is app(i0, i1)
    end = run(prefix, [("dr", 1)])
    assert end is triple(n0, n1, i1)
    # Independent left and right register readings agree up to the renamings.
    l, r = [lam("x y z", var(t)) for t in ["x", "y"]]
    assert run(app(data, l), [("", 4)]) is n0
    assert run(app(data, r), [("", 4)]) is n1
    assert run(app(maker, spine, spine), [("", 2), ("drr", 2), ("dr", 2)]) is triple(spine, spine, I)
    start, seen = (0, 1), []
    while start not in seen:
        seen.append(start)
        start = tuple(1-n for n in start)
    assert all(any(p[c] == 0 for p in seen) for c in [0, 1])
    assert start == (0, 1) and (0, 0) not in seen
    return seen


def growth():
    # For a candidate minimum h the earliest compulsory thread violation
    # is at (L-b)*j >= h. Check strict inequalities at all earlier times.
    count = 0
    for L in range(1, 14):
        for b in range(L):
            for h in range(1, 38):
                j = 0
                while L*j < h+b*j:
                    assert h + L*(j+1) > h-1 + b*j
                    j += 1
                assert j == (h+L-b-1)//(L-b) and j <= h
                count += 1
    return count


LEAN = r"""import Std

namespace FreshGuards

abbrev Fits := Nat → Nat → Nat → Prop

-- Fits r i p says that the target at i can be met at rank r within p.
structure Prices (W Z : Fits) (L h : Nat) : Prop where
  baseW : ∀ i p, W 0 i p → i ≤ p
  stepW : ∀ r i p, W (r+1) (i+1) p → W r (i+1) p ∨ W r i p
  baseZ : ∀ i p, Z 0 i p → h + L*i ≤ p
  stepZ : ∀ r i p, Z (r+1) i p → Z r i p ∨
    ∃ live : Nat → Prop, live 0 ∧
      (∀ j, live j → W r (L*(i+j)) p) ∧
      (∀ j, live j → Z r (i+j+1) p ∨ live (j+1))

variable {W Z : Fits} {L h : Nat} (t : Prices W Z L h)
include t

theorem loss (r i p : Nat) (e : W r i p) : i ≤ p+r := by
  induction r generalizing i with
  | zero => simpa using t.baseW i p e
  | succ r ih =>
    cases i with
    | zero => omega
    | succ i =>
      rcases t.stepW r i p e with a | a
      · have := ih (i+1) a
        omega
      · have := ih i a
        omega

theorem cost (pos : 0 < L) (r i p : Nat) (e : Z r i p) : h + L*i ≤ p := by
  induction r generalizing i with
  | zero => exact t.baseZ i p e
  | succ r ih =>
    rcases t.stepZ r i p e with a | ⟨live, first, thread, next⟩
    · exact ih i a
    apply Nat.le_of_not_lt
    intro bad
    have always (j : Nat) : live j := by
      induction j with
      | zero => exact first
      | succ j hj =>
        rcases next j hj with a | a
        · have bound := ih _ a
          have le := Nat.mul_le_mul_left L (show i ≤ i+j+1 by omega)
          omega
        · exact a
    have bound := loss t _ _ _ (thread _ (always (p+r+1)))
    have le := Nat.mul_le_mul_right (i+(p+r+1)) pos
    omega

theorem escape (b i : Nat) (lt : b < L)
    (live : Nat → Prop) (first : live 0)
    (next : ∀ j, live j → live (j+1) ∨
      ∃ r p, Z r (i+j+1) p ∧ p < h + L*i + b*j)
    (often : ∀ m, ∃ j, m ≤ j ∧ (live j →
      ∃ r p, W r (L*(i+j)) p ∧ r+p < h + L*i + b*j)) :
    False := by
  have always (j : Nat) : live j := by
    induction j with
    | zero => exact first
    | succ j hj =>
      rcases next j hj with a | ⟨r,p,z,small⟩
      · exact a
      have bound := cost t (by omega) _ _ _ z
      have le := Nat.mul_le_mul_right j (Nat.le_of_lt lt)
      rw [Nat.mul_succ, Nat.mul_add] at bound
      omega
  obtain ⟨j,big,a⟩ := often h
  obtain ⟨r,p,w,small⟩ := a (always j)
  have bound := loss t _ _ _ w
  rw [Nat.mul_add] at bound
  have le := Nat.mul_le_mul_right j (show b+1 ≤ L from lt)
  rw [Nat.add_mul, Nat.one_mul] at le
  omega

#print axioms loss
#print axioms cost
#print axioms escape
end FreshGuards
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        cases = [(L, j) for L in range(1, 6) for j in range(7)]
        for L, j in cases:
            test(L, j)
        print(json.dumps(dict(links="one direct Q with constant back, J stub",
                              controllers=len(cases), max_key_depth=35,
                              growth_checks=growth(), paired_walk=swap()), indent=2))
