"""Cyclic register, positive powers and a common endpoint on a finite table."""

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
    child = driver(d, field(d, call), z)
    out = [lam(names+" y z", pair(field(d, call), field(d, child, y)))]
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


def X(q):
    return driver(d, q, tag)


def H(q):
    return field(d, X(q))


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
    # Before the X slot is opened it contains a literal copy of the prior key.
    m = run(B, front)
    return at(m, register, lambda _: common(n-1))


def lift(prefix, actions):
    return [(prefix+p, n) for p, n in actions]


def check_cycle(i):
    old = common(i)
    assert run(B, path(i, front)) is old is run(iterate(H, i, B), path(i, back))
    layer = run(X(old), [("", 8)])
    assert layer is pair(H(old), field(d, X(H(old)), old))
    # From X(B) one arm opens it and moves down the register by a back.
    # The other arm advances B in X(B) by a front. Both reach X(M(B)).
    nxt = run(layer, lift(jold+"lr", back))
    assert get(nxt, jold) is X(common(i+1))
    assert get(nxt, jroot) is old is get(nxt, jtail)
    assert run(X(B), lift("lr", path(i+1, front))) is get(nxt, jold)


def F(q):
    return pair(field(d, q), field(d, q, B))


def check_stride(L, i):
    r = var("r")
    op = lam("r y z", pair(field(d, app(r, r, y, z)),
                          field(d, app(r, r, iterate(H, L, y), z), y)))

    def Z(c):
        return app(op, op, c, app(Om, K))

    w = iterate(H, i*L, B)
    vi = field(d, Z(w))
    zpair = run(Z(w), [("", 3)])
    assert zpair is pair(vi, field(d, Z(iterate(H, L, w)), w))
    assert run(B, path(i*L, front)) is common(i*L) is run(w, path(i*L, back))
    # At any i the update and old register have a literal common reduct.
    y1 = run(zpair, lift(jold+"lr", path((i+1)*L, back)))
    y2 = run(Z(w), lift("lr", path(i*L, back)))
    y2 = run(y2, lift("lr"+register*(i*L), path(L, front)))
    assert get(y1, jold) is y2 is Z(common((i+1)*L))


def common_power(n):
    # Give a single common endpoint for the first n+1 iterates of a
    # delayed identity-update driver. No claim of minimal cost.
    r = var("r")
    op = lam("r z", F(app(r, r, z)))
    direct = app(op, op, tag)
    q = app(I, I, direct)
    assert run(direct, [("", 2)]) is F(direct)
    levels = [[""]]
    for _ in range(n):
        levels.append([p+c for p in levels[-1] for c in ("dlr"+groot, jold)])
    target = iterate(F, n, direct)
    for i in range(n+1):
        term = iterate(F, i, q)
        # The equal-depth steps are in disjoint contexts.
        term = run(term, [(p, 2) for p in levels[i]])
        for j in range(i, n):
            term = run(term, [(p, 2) for p in levels[j]])
        assert term is target
    return n+1


def arithmetic():
    tested = tight = 0
    for L in range(1, 12):
        for r in range(1, 23):
            for c in range(2*r*L+1):
                for s in (0, 1, 11):
                    # j first departure, or the final comparison after r old choices.
                    best = min([s+L*(j+1) for j in range(r)]+[max(0, s+L*r-c)])
                    assert best == max(0, min(s+L, s+L*r-c))
                    assert best >= s+L or best+c >= s+r*L
                    assert c > L*(r-1) or best == s+L
                    tight += int(best < s+L and best+c == s+r*L)
                    tested += 1
    return tested, tight


def controls():
    for i in range(22):
        check_cycle(i)
    for L in range(1, 6):
        for i in range(6):
            check_stride(L, i)
    tested, tight = arithmetic()
    return dict(table="cyclic X at each front, omega backs, J stubs",
                cycle_turns=22, stride_cases=30,
                common_powers=common_power(6),
                bound_cases=tested, equality_in_second_branch_only=tight)


LEAN = r"""import Std

namespace LimitRegister

-- fit a i p records a price at most p at key W_i with rank a.
theorem cyclic {R : Type} {lt : R → R → Prop} (wf : WellFounded lt)
    (fit : R → Nat → Nat → Prop) (h : Nat → Nat)
    (up : ∀ i, h i < h (i+1))
    (step : ∀ a i p, fit a (i+1) p → h (i+1) ≤ p ∨
      ∃ b, lt b a ∧ ((∃ j, fit b (i+j+2) p) ∨ (∀ j, fit b (i+j) p)))
    (a : R) (i p : Nat) (e : fit a (i+1) p) : h (i+1) ≤ p := by
  have mono (m j : Nat) : h m ≤ h (m+j) := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      exact Nat.le_trans ih (Nat.le_of_lt (up (m+j)))
  have high (n : Nat) : n ≤ h n := by
    induction n with
    | zero => omega
    | succ n ih => have := up n; omega
  induction a using wf.induction generalizing i with
  | h a ih =>
    rcases step _ _ _ e with e | ⟨b,l,alt⟩
    · exact e
    rcases alt with ⟨j,d⟩ | old
    · have lo := mono (i+1) (j+1)
      rw [show i+1+(j+1) = i+j+1+1 by omega] at lo
      have hi := ih b l (i+j+1) d
      omega
    · have hi := ih b l (i+p) (by rw [Nat.add_assoc]; exact old (p+1))
      have := high (i+p+1)
      omega

-- Follow a chosen positive power. j counts prior old matches, s is
-- the guard cost removed on reaching the target, and a is the cost
-- on the power arm. stop is a comparison in a fresh slot.
theorem powers (p L i r s a c n : Nat)
    (trace : Nat → Prop) (start : trace 0)
    (budget : n+s ≤ p+L*i+a)
    (stop : ∀ j, j < r → trace j → p+L*(i+j+1) ≤ n ∨ trace (j+1))
    (last : trace r → p+L*(i+r) ≤ c+n) :
    s+L ≤ a ∨ s+L*r ≤ a+c := by
  by_cases ok : s+L ≤ a
  · exact Or.inl ok
  right
  have all (j : Nat) (le : j ≤ r) : trace j := by
    induction j with
    | zero => exact start
    | succ j ih =>
      rcases stop j le (ih (by omega)) with h | h
      · rw [Nat.mul_succ, Nat.mul_add] at h
        omega
      · exact h
  have h := last (all r (by omega))
  rw [Nat.mul_add] at h
  omega

#print axioms cyclic
#print axioms powers
end LimitRegister
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(controls(), indent=2))
