"""Check finite head traces by a closure machine with marks on roots."""
from collections import Counter
from dataclasses import dataclass
import json
import sys


def lam(xs, t):
    for x in reversed(xs.split()):
        t = ("lam", x, t)
    return t


def app(t, *xs):
    for x in xs:
        t = ("app", t, x)
    return t


def power(u, k, t):
    for _ in range(k):
        t = app(u, t)
    return t


I = lam("id", "id")
F = lam("base q", app("q", "base"))
delta = lam("d", app("d", "d"))
omega = app(delta, delta)


@dataclass(frozen=True, slots=True)
class Closure:
    term: object
    env: dict
    marks: frozenset = frozenset()

    def add(self, added):
        return Closure(self.term, self.env, self.marks | added)

    def chase(self):
        x = self
        while isinstance(x.term, str) and x.term in x.env:
            x = x.env[x.term].add(x.marks)
        return x


@dataclass(frozen=True, slots=True)
class Pop:
    name: str
    arity: int
    rank: int
    parents: frozenset
    fields: tuple


def head(t, fields=0):
    stack, out = [], []
    c = Closure(t, {})
    for _ in range(500000):
        c = c.chase()
        if isinstance(c.term, str):
            assert c.term == "z"
            return out, len(stack)
        kind, x, y = c.term
        if kind == "app":
            stack.append((Closure(y, c.env), c.marks))
            c = Closure(x, c.env)
            continue
        assert kind == "lam" and stack
        rank = max((out[i].rank + 1 for i in c.marks), default=0)
        data = ()
        if x == "project":
            data = tuple(arg.chase().term for arg, _ in stack[-fields:][::-1])
        mark = frozenset([len(out)])
        out.append(Pop(x, len(stack), rank, c.marks, data))
        arg, old = stack.pop()
        c = Closure(y, {**c.env, x: arg.add(mark)}, old | mark)
    raise AssertionError("finite test did not reach its stop")


def setup(m, b, tag):
    ps = [f"p{i}" for i in range(m)]
    values = [lam("a", power("a", i, "a")) for i in range(m)]
    h = lam(" ".join(["project", *ps[1:], "unused", "answer"]), "answer")
    update = lam("v", app("h", *ps, "w", power("g", b, "v")))
    call = app("u", "u", *ps, "w", "h", update, "f")
    v = lam(" ".join(["u", *ps, "w h g f"]), app("g", app("f", call)))
    x = app(v, v, *values, tag, h, lam("zero", "zero"), F)
    return x, tuple(values + [tag])


def marked(m, b, n, k, tag):
    x, values = setup(m, b, tag)
    # Run through one final dispatch. Its observer returns a fresh name.
    stop = lam("finish", "z")
    raw, arity = head(app(x, *([I] * n), stop, *([omega]*k)), m+1)
    assert arity == k
    first = [i for i, p in enumerate(raw) if p.name == "u"]
    assert len(first) == n + 1
    donors = [i+m+2 for i in first]
    labels = []
    total = 0
    for j, s in enumerate(first):
        assert raw[s].parents == set(first[:j])
        for offset in range(m+5):
            p = raw[s+offset]
            assert p.rank == j+offset
            assert p.arity == m+5-offset+n+1-j+k
            if offset:
                assert s+offset-1 in p.parents
        assert raw[donors[j]].name == "h"
        end = first[j+1] if j < n else len(raw)
        hops = [p for p in raw[s:end] if p.name == "project"]
        assert len(hops) == len(labels)
        for pop, index in zip(hops, labels, strict=True):
            assert pop.parents == set(donors[:index+1])
            assert pop.rank == index+m+3
            assert pop.arity == m+2+n+1-j+k
            assert pop.fields == values
        assert Counter(labels) == {i: b**(j-i-1) for i in range(j)}
        total += len(hops)
        labels = [j] + labels*b
    # Compare only ordinary steps before entry at the cut.
    prefix, arity = head(app(power(F, n, "z"), *([I]*n), stop, *([omega]*k)))
    assert arity == k+1
    keep = {i: p for i, p in enumerate(raw[:first[-1]]) if p.name in ("base", "q", "id")}
    numbering = {i: j for j, i in enumerate(keep)}
    for p, q in zip(keep.values(), prefix, strict=True):
        assert (p.name, p.arity) == (q.name, q.arity)
        assert {numbering[i] for i in p.parents if i in keep} == q.parents
        assert q.rank <= p.rank
    return total


def control(n):
    h = lam("project a unused answer", "answer")
    a = lam("outer y", app("outer", app("outer", "y")))
    q = lam("holder", app(h, I, I, I, "holder"))
    u = app(power(F, n, "z"), *([I] * n))
    trace, remainder = head(app(power(a, n*n, q), u), 3)
    assert remainder == 0
    test = [p for p in trace if p.name == "project"]
    assert len(test) == 2**(n*n)
    assert all(not p.parents and p.rank == 0 and p.arity == 4 and
               p.fields == (I, I, I) for p in test)
    return len(test)


def checks():
    examples = uses = 0
    for m in (1, 2, 4):
        for b in (2, 3, 5):
            for n in range(1, 5):
                for k in (0, 2):
                    for tag in (I, omega):
                        uses += marked(m, b, n, k, tag)
                        examples += 1
    return dict(marked=examples, projection_uses=uses,
                zero_rank_controls=[control(n) for n in (1, 2, 3)])


LEAN = r"""import Init
namespace Uses
set_option autoImplicit false

def copies (l : List Nat) : Nat → List Nat
  | 0 => []
  | b+1 => copies l b ++ l

def groups (b : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => n :: copies (groups b n) b

theorem countCopies (l : List Nat) (i b : Nat) :
    (copies l b).count i = b * l.count i := by
  induction b with
  | zero => simp [copies]
  | succ k ih => simp [copies, ih, Nat.succ_mul]

theorem countGroups (b i n : Nat) :
    (groups b n).count i = if i < n then b^(n-1-i) else 0 := by
  induction n with
  | zero => simp [groups]
  | succ k ih =>
    rw [groups, List.count_cons, countCopies, ih]
    by_cases h : i < k
    · have e : k-i = (k-1-i)+1 := by omega
      simp [h, show i < k+1 by omega, show k ≠ i by omega, e,
            Nat.pow_succ, Nat.mul_comm]
    · by_cases a : i = k
      · subst i
        simp
      · simp [h, show ¬ i < k+1 by omega, Ne.symm a]

theorem rankBounds {c j m start donor use : Nat}
    (low : j-c ≤ start) (high : use ≤ j+m+3+c)
    (chain : start + (m+2) ≤ donor) (pop : donor < use) :
    j-c+m+2 ≤ donor ∧ donor ≤ j+c+m+2 ∧ j-c+m+3 ≤ use := by omega

#print axioms countGroups
#print axioms rankBounds
end Uses
"""


if __name__ == "__main__":
    assert __debug__
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        print(json.dumps(checks(), sort_keys=True, indent=2))
