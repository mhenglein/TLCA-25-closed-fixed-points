"""Local checks on pending operators, generations and finite trial schedules."""
import json
from pathlib import Path
from runpy import run_path
import sys


machine = run_path(str(Path(__file__).resolve().parents[1] / "matched-calls/trace.py"))
app, lam, power, head, setup = (machine[k] for k in "app lam power head setup".split())
I, F, omega = (machine[k] for k in ("I", "F", "omega"))
P = lam("s w r q b t u v", app("u", "v"))


def guard(t, i):
    if isinstance(t, str):
        return app(i, t)
    kind, a, b = t
    node = lam(a, guard(b, i)) if kind == "lam" else app(guard(a, i), guard(b, i))
    return app(i, node)


def half(t, a):
    r = lam("i", guard(t, "i"))
    return lam("half", app("half", P, a, r, I, app("half", "half")))


def free(t):
    if isinstance(t, str):
        return {t}
    kind, a, b = t
    return free(b) - {a} if kind == "lam" else free(a) | free(b)


def sub(t, x, arg):
    if isinstance(t, str):
        return arg if t == x else t
    kind, a, b = t
    if kind == "lam":
        if a == x or x not in free(b):
            return t
        assert a not in free(arg)
        return lam(a, sub(b, x, arg))
    return app(sub(a, x, arg), sub(b, x, arg))


def steps(t):
    if isinstance(t, str):
        return
    kind, a, b = t
    if kind == "lam":
        for v in steps(b):
            yield lam(a, v)
        return
    if a[0] == "lam":
        yield sub(a[2], a[1], b)
    for v in steps(a):
        yield app(v, b)
    for v in steps(b):
        yield app(a, v)


def contains_pair(t):
    if isinstance(t, str):
        return False
    kind, a, b = t
    if kind == "lam":
        return contains_pair(b)
    return (a[:2] == b[:2] == ("lam", "half") or
            contains_pair(a) or contains_pair(b))


def front(t, a, b):
    left, right = half(t, a), half(t, b)
    op = app(right, P, a, lam("i", guard(t, "i")), I)
    assert next(steps(app(left, right))) == app(op, app(right, right))
    release = guard(t, I)
    seen, todo = set(), [op]
    while todo:
        u = todo.pop()
        assert u[0] == "app" and not free(u) and not contains_pair(u)
        assert len(seen) < 100 and u not in seen
        seen.add(u)
        after = set(steps(u))
        assert after
        todo.extend(after.difference(seen, todo, [release]))
    # With omega labels a step can be a loop. Check that release is
    # actually reachable from every pending state.
    good = {release}
    while seen - good:
        more = {u for u in seen - good if any(v in good for v in steps(u))}
        assert more
        good.update(more)
    return len(seen)


def generation(a, b, n, k):
    start = app(half(F, a), half(F, b))
    stop = lam("stop", "z")
    args = [I]*n + [stop] + [omega]*k
    filled, remaining = head(app(start, *args))
    raw, first_arity = head(app(power(F, n, "z"), *args))
    assert remaining == k and first_arity == k+1
    events = [j for j, p in enumerate(filled) if p.name == "half"]
    assert len(events) == 2*(n+1)
    cut = events[-2]
    for i, j in enumerate(events[::2]):
        assert filled[j].rank == i and filled[j].arity == n-i+k+2
        assert filled[j].parents == set(events[:2*i:2])
    base = [p for p in filled[:cut] if p.name == "base"]
    assert [p.arity for p in base] == [p.arity for p in raw if p.name == "base"]
    assert all(p.name != "d" for p in filled)


def selector(n):
    q = lam("aa dd", "aa")
    for _ in range(n):
        q = lam("aa dd", app("dd", q))
    return q


def pair(a, d):
    return lam("cons", app("cons", a, d))


def catalog(m, b):
    x, fields = setup(m, b, I)
    assert x[2] == F
    t = lam("counter", app(x[1], lam("x rest", app("rest", "x")), "counter"))
    return pair(I, pair(t, omega)), fields


def trial(cat, q, u):
    count = lam("y", u)
    for _ in range(q):
        count = lam("y", app("y", count))
    return app(cat, selector(1), count)


def schedule(m, b, q, k, delay):
    cat, fields = catalog(m, b)
    t = power(I, delay, trial(cat, q, "z"))
    trace, arity = head(app(t, *([omega]*k)), m+1)
    assert arity == k
    starts = [i for i, p in enumerate(trace) if p.name == "u"]
    assert len(starts) == q+1
    donors = [s+m+2 for s in starts]
    labels = []
    for j, s in enumerate(starts):
        assert trace[s].parents == set(starts[:j])
        for r in range(m+5):
            pop = trace[s+r]
            assert pop.rank == j+r and pop.arity == m+5-r+1+k
            if r:
                assert s+r-1 in pop.parents
        assert trace[donors[j]].name == "h"
        end = starts[j+1] if j < q else len(trace)
        uses = [p for p in trace[s:end] if p.name == "project"]
        for p, h in zip(uses, labels, strict=True):
            assert p.arity == m+2+1+k and p.rank == h+m+3
            assert p.parents == set(donors[:h+1]) and p.fields == fields
        if j < q:
            labels = [j] + labels*b
    return len(labels)


def stream(cat, n, j, k, pad=False):
    base = selector(0)
    if pad:
        dummy = half(F, omega)
        base = app(lam('garbage', base), pair(app(dummy, dummy), omega))
        assert contains_pair(base) and next(steps(base)) == selector(0)
    def arg(d):
        return base if not d else lam('aa dd', app('dd', arg(d-1)))

    # Unroll a finite prefix with one catalogue row and q from 0 to the entry.
    tail = omega
    for d in reversed(range(1, j+1)):
        entry = app("slot", arg(d-1))
        for q in range(d+1):
            entry = trial(cat, q, entry)
        tail = pair(entry, tail)
    op = lam("slot", pair(I, tail))
    # Make the cut a projection to read back the first argument syntactically.
    cut = lam("project", "z")
    trace, arity = head(app(power(op, n, cut), selector(j), *([omega]*k)), 1)
    assert arity == k
    assert trace[-1].fields == (arg(j-n),)
    assert all(p.name not in ("half", "d") for p in trace)
    assert sum(p.name == "u" for p in trace) == sum(
        (d+1)*(d+2)//2 for d in range(j-n+1, j+1))


def checks():
    labels = (I, selector(0), omega)
    fronts = [front(t, a, b) for t in (F, omega) for a in labels for b in labels]
    runs = trials = groups = streams = 0
    for k in (0, 3):
        for n in range(1, 6):
            for a in labels:
                for b in labels:
                    generation(a, b, n, k)
                    runs += 1
            if n <= 3:
                for j in (n, n+1):
                    for pad in (True, False):
                        stream(catalog(1, 2)[0], n, j, k, pad)
                        streams += 1
        for m in (1, 2, 4):
            for b in (2, 3):
                for q in range(5):
                    for delay in (0, 23):
                        groups += schedule(m, b, q, k, delay)
                        trials += 1
    return dict(front_sizes=fronts, mixed_runs=runs, trials=trials,
                final_uses=groups, stream_prefixes=streams)


LEAN = r"""import Init
namespace Stack
set_option autoImplicit false

-- Locally nameless syntax. Arbitrary free names are permitted.
inductive T where
  | name (i : Nat)
  | bvar (k : Nat)
  | app (l r : T)
  | lam (u : T)
open T

def ok (d : Nat) : T → Prop
  | name _ => True
  | bvar k => k < d
  | app l r => ok d l ∧ ok d r
  | lam u => ok (d+1) u

def openAt (a : T) (d : Nat) : T → T
  | name i => name i
  | bvar k => if k = d then a else bvar k
  | app l r => app (openAt a d l) (openAt a d r)
  | lam u => lam (openAt a (d+1) u)

theorem inert {m : T} {n d : Nat} (h : ok n m) (le : n ≤ d) (a : T) :
    openAt a d m = m := by
  induction m generalizing n d with
  | name => rfl
  | bvar k =>
    simp only [ok] at h
    simp [openAt, show k ≠ d by omega]
  | app l r il ir => simp [openAt, il h.1 le, ir h.2 le]
  | lam u ih => simp [openAt, ih (n := n+1) (d := d+1) h (by omega)]

-- Only root contractions with locally closed operands and right lifts.
inductive Step : T → T → Prop where
  | root {u a : T} (body : ok 1 u) (arg : ok 0 a) :
      Step (app (lam u) a) (openAt a 0 u)
  | right (l : T) {r s : T} (e : Step r s) : Step (app l r) (app l s)

variable (p r i : T)
def front (a x : T) := app (app (app (app x p) a) r) i
def body (a : T) := app (front p r i a (bvar 0)) (app (bvar 0) (bvar 0))
def D (a : T) := lam (body p r i a)
def pair (a b : T) := app (D p r i a) (D p r i b)
def O (a b : T) := front p r i a (D p r i b)

variable (hp : ok 0 p) (hr : ok 0 r) (hi : ok 0 i)
theorem weaken {m : T} {n : Nat} (h : ok n m) : ok (n+1) m := by
  induction m generalizing n with
  | name => trivial
  | bvar => exact Nat.lt_succ_of_lt h
  | app _ _ ih ik => exact ⟨ih h.1, ik h.2⟩
  | lam _ ih => exact ih (n := n+1) h

include hp hr hi
theorem raw {a b : T} (ha : ok 0 a) (hb : ok 0 b) :
    Step (pair p r i a b) (app (O p r i a b) (pair p r i b b)) := by
  have scope (x : T) (hx : ok 0 x) : ok 1 (body p r i x) := by
    simp [ok, body, front, weaken hp, weaken hr, weaken hi, weaken hx]
  have e := Step.root (scope a ha) (show ok 0 (D p r i b) from scope b hb)
  simpa only [pair, O, D, body, front, openAt, ite_true, inert ha (Nat.le_refl _),
              inert hp (Nat.le_refl _), inert hr (Nat.le_refl _),
              inert hi (Nat.le_refl _)] using e

def trace (a b : T) : Nat → T
  | 0 => pair p r i a b
  | n+1 => app (O p r i a b) (trace b b n)

theorem infinite {a b : T} (ha : ok 0 a) (hb : ok 0 b) (n : Nat) :
    Step (trace p r i a b n) (trace p r i a b (n+1)) := by
  induction n generalizing a with
  | zero => exact raw p r i hp hr hi ha hb
  | succ _ ih => exact Step.right _ (ih hb)

#print axioms infinite
end Stack
"""


if __name__ == "__main__":
    assert __debug__
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        print(json.dumps(checks(), sort_keys=True, indent=2))
