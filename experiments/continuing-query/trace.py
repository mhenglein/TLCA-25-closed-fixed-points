"""Finite closure traces for the level, gate and supply tests."""
from dataclasses import dataclass
import json
from pathlib import Path
from runpy import run_path
import sys


core = run_path(str(Path(__file__).resolve().parents[1] / "matched-calls/trace.py"))
lam, app, omega = (core[k] for k in ("lam", "app", "omega"))
I = lam("iv", "iv")
relay = lam("u", app("c", app(I, "u")))
F = lam("x c", app("c", app(I, app("x", relay))))


def label(t, level):
    if isinstance(t, str):
        return (level, "var", t, None)
    k, a, b = t
    return level, k, (label(a, level) if k == "app" else a), label(b, level)


def unroll(n):
    t = label("stop", n)
    for j in reversed(range(n)):
        t = j, "app", label(F, j), t
    return -1, "app", t, label("observer", -1)


def guarded(tag, m):
    k = lam(" ".join(["gate", *[f"skip{i}" for i in range(m)], "return"]), "return")

    def wrap(t):
        return app("g", tag, *([I]*m), t)

    def decorate(t):
        if isinstance(t, str):
            return wrap(t)
        h, a, b = t
        return wrap((h, decorate(a) if h == "app" else a, decorate(b)))

    d = lam("d g", wrap(app(decorate(F), app("d", "d", "g"))))
    return label(app(app(d, d, k), "observer"), -1)


@dataclass(frozen=True, slots=True)
class Closure:
    syntax: tuple
    env: dict
    marks: frozenset = frozenset()

    def add(self, more):
        return Closure(self.syntax, self.env, more | self.marks)


@dataclass(frozen=True, slots=True)
class Pop:
    name: str
    level: int
    height: int
    rank: int
    parents: frozenset
    source: int


def observe(t, depth):
    c = Closure(t, {})
    stack, visits, pops, ends = [], [], [], []
    for _ in range(500000):
        level, kind, a, b = c.syntax
        visits.append((level, len(stack)))
        if kind == "app":
            stack.append((Closure(b, c.env), c.marks, level))
            c = Closure(a, c.env)
        elif kind == "lam":
            n = len(pops)
            u, old, src = stack.pop()
            mark = frozenset([n])
            rank = max((pops[i].rank+1 for i in c.marks), default=0)
            pops.append(Pop(a, level, len(stack)+1, rank, c.marks, src))
            c = Closure(b, {**c.env, a: u.add(mark)}, old | mark)
        elif a in c.env:
            c = c.env[a].add(c.marks)
        else:
            assert a == "observer" and len(stack) == 1
            ends.append((len(visits), len(pops)))
            if len(ends) == depth:
                return visits, pops, ends
            c = stack.pop()[0]
    raise RuntimeError("no requested display within test budget")


def jumps(xs):
    return max(abs(i-j) for i, j in zip(xs, xs[1:]))


def checks():
    depth = 32
    visits, pops, ends = observe(unroll(depth), depth)
    assert max(h for _, h in visits) == 2
    assert max(abs(p.level-p.source) for p in pops) == 1
    v0 = p0 = 0
    for j, (v1, p1) in enumerate(ends):
        vs = [l for l, _ in visits[v0:v1]]
        ps = [p.level for p in pops[p0:p1]]
        assert max(ps) == max(vs) == j
        assert jumps(vs) <= 1 and jumps(ps) <= 1
        assert max(vs[0], vs[-1], ps[0], ps[-1]) <= 0
        v0, p0 = v1, p1
    interior = [(l, h) for l, h in visits if l >= 0]
    sizes = []
    for m in (0, 1, 3):
        runs = [observe(guarded(a, m), depth) for a in (I, omega)]
        assert runs[0] == runs[1]
        _, decorated, bounds = runs[0]
        gates = [p for p in decorated if p.name == "gate"]
        for p, (j, h) in zip(gates, interior, strict=True):
            assert p.rank >= j+2 and p.height == h+m+2
        keep = [i for i, p in enumerate(decorated) if p.name in ("x", "c", "iv", "u")]
        order = {i: k for k, i in enumerate(keep)}
        assert len(bounds) == depth
        for (_, stop), (_, after) in zip(ends, bounds, strict=True):
            assert sum(i < after for i in keep) == stop
        for i, q in zip(keep, pops, strict=True):
            p = decorated[i]
            assert (p.name, p.height) == (q.name, q.height)
            assert {order[j] for j in p.parents if j in order} == q.parents
            assert p.rank >= q.rank
        sizes.append(len(decorated))
    return dict(displays=depth, peak_height=2, visits=len(visits), pops=len(pops),
                gates=len(interior), supplies=sum(len(q.parents) for q in pops),
                pops_with_gates=sizes)


LEAN = r"""import Init
namespace Gates
set_option autoImplicit false

-- A common trace induces an ordered partial bijection on source events.
def ordered (R : Nat → Nat → Prop) : Prop :=
  ∀ {a b c d}, R a b → R c d → (a < c ↔ b < d)

theorem both {R : Nat → Nat → Prop} (h : ordered R)
    {x y p q u v : Nat} (xy : x < y)
    (e : R x p) (f : R q x) (g : R y u) (k : R v y) (ne : x ≠ p) :
    min p q < x ∧ x < max p q ∧ min p q < min u v ∧ max p q < max u v := by
  have := h e f
  have := h f e
  have := (h e g).mp xy
  have := (h f k).mpr xy
  omega

variable {R E : Nat → Nat → Prop}
def covers (R E : Nat → Nat → Prop) : Prop :=
  ∀ {i j}, R i j → ∀ k, E i k → ∃ l, E j l ∧ R k l

theorem align (ord : ordered R) (forth : covers R E)
    (back : covers (fun i j => R j i) E)
    {i : Nat} (hi : R i i) (k : Nat) (hk : E i k) : R k k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨j,hj,ej⟩ := forth hi n hk
    obtain ⟨l,hl,el⟩ := back hi n hk
    change R l n at el
    rcases Nat.lt_trichotomy j n with h | h | h
    · exact False.elim (Nat.lt_irrefl j ((ord (ih j h hj) ej).mp h))
    · exact h ▸ ej
    · have lt := (ord el ej).mpr h
      exact False.elim (Nat.lt_irrefl l ((ord (ih l lt hl) el).mpr lt))

inductive Reach (E : Nat → Nat → Prop) (a : Nat) : Nat → Prop where
  | start : Reach E a a
  | step {b c : Nat} : Reach E a b → E b c → Reach E a c

theorem bound (ord : ordered R) (forth : covers R E)
    (back : covers (fun i j => R j i) E)
    (height : Nat → Nat) (c : Nat)
    (low : ∀ i, R i i → height i < c)
    {a b : Nat} (ha : R a a) (path : Reach E a b) : height b < c := by
  apply low
  induction path with
  | start => exact ha
  | step _ edge ih => exact align ord forth back ih _ edge

#print axioms both
#print axioms bound
end Gates
"""


if __name__ == "__main__":
    assert __debug__
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        print(json.dumps(checks(), sort_keys=True, indent=2))
