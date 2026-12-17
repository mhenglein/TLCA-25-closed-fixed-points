"""Replay the link-tree unions on a finite closed table. No trial enumerator."""

from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs" / "trace.py"))
var, lam, app, get, at, run, pair, I, K, omega = (
    beta[name] for name in "var lam app get at run pair I L omega".split()
)
Om = app(omega, omega)
a, b, k, y, z = map(var, "a b k y z".split())
N = 3
names = " ".join(f"prog{i}" for i in range(N+2*(N+2)+1))


def numeral(n):
    return lam("h", app(var("h"), *([I]*(n+1))))


def base(d, level, index, key=None):
    args = (*d, a, index) if key is None else (*d, a, index, key)
    i = N + 2*level
    return app(d[i], *args), app(d[i+1], *args)


def field(d, old, key=None):
    front, tail = base(d, 0 if key is None else N+1, numeral(0), key)
    return lam("a", app(front, app(a, old), tail))


def call(d, i, c, arg=None):
    tag = app(d[-1], d[-1], I) if arg is None else arg
    return app(d[i], *d, c, tag)


def update(d, i, c):
    return field(d, call(d, i, c))


def install():
    d = tuple(map(var, names.split()))
    out = []
    for i in range(N):
        nxt = y if i == 0 else update(d, i-1, y)
        out.append(lam(names+" y z", pair(field(d, call(d, i, y, z)),
                                           field(d, call(d, i, nxt, z), y))))
    om = app(d[-1], d[-1])
    for i in range(N+2):
        key = b if i == N+1 else None
        f, g = base(d, i, k, key)
        h, w = base(d, i+1 if i < N else i, numeral(i+1 if i < N else 0), key)
        answer = call(d, i, field(d, om)) if i < N else om

        def payload(value):
            if key is not None:
                return pair(key, I)
            return app(k, I, lam("c r", app(var("r"), value, I)), k, K)

        pars = names + (" a k" if key is None else " a k b")
        out.append(lam(pars+" y z", app(f, app(a, payload(answer)), app(app(h, y, w), z))))
        out.append(lam(pars, app(app(h, app(a, payload(om)), w), g)))
    out.append(omega)
    assert len(out) == len(d) and all(q.normal and not q.free for q in out)
    return tuple(out)


d = install()
B = field(d, Om)
head, front, back = len(d)+2, len(d)+4, len(d)+2


def stage(i):
    return "d" + "rl"*i


def slot(i):
    return stage(i)+"lrr"


def register(i):
    return slot(i)+"lr"


# A tuple records the front prefix. None is an unreleased address.
def link(i, child):
    return (None,)*i + (child,)


def join(x, y):
    if len(x) > len(y):
        return join(y, x)
    return tuple(b if a is None else a if b is None else join(a, b)
                 for a, b in zip(x, y)) + y[len(x):]


def events(x, path=""):
    for i, child in enumerate(x):
        yield (path+stage(i), front)
        if child is not None:
            yield (path+slot(i), i+7)
            yield from events(child, path+register(i))


def extend(x, y):
    assert join(x, y) == y
    done = set(events(x))
    return [e for e in events(y) if e not in done]


@cache
def spell(x):
    q = run(B, list(events(x)))
    for i, child in enumerate(x):
        if child is not None:
            assert get(q, slot(i)) is call(d, i, spell(child))
    return q


def uniform(i):
    return [(stage(j), front) for j in range(i)] + [
        (stage(i)+"r", back), (slot(i+1), i+7)
    ]


def compare(x, y):
    z = join(x, y)
    assert set(events(z)) == set(events(x)) | set(events(y))
    assert run(spell(x), extend(x, z)) is spell(z) is run(spell(y), extend(y, z))
    assert rank(z) == max(rank(x), rank(y))
    return z


# Descending Cantor coefficients below omega^N, using ordinary addition.
def add_mu(r, i):
    j = N-1-i
    return r[:j] + (r[j]+1,) + ((0,)*(i-1)+(1,) if i else ())


def rank(x):
    return max((add_mu(rank(c), i) for i, c in enumerate(x) if c is not None),
               default=(0,)*N)


def independent(x, acc=()):
    # Read from outside, ignoring powers swallowed by a later ordinal of
    # strictly higher degree to their right in the inside-out sum.
    if all(c is None for c in x):
        r = [0]*N
        for power in acc:
            r[N-1-power] += 1
        return tuple(r)
    best = (0,)*N
    for i, c in enumerate(x):
        if c is None:
            continue
        tail = list(acc)
        for power in ([0, i] if i else [0]):
            if not tail or power >= tail[-1]:
                tail.append(power)
        best = max(best, independent(c, tuple(tail)))
    return best


def check_driver(m, initial, reps):
    reg = initial
    assert m > 0
    i = m-1
    r1 = compare(initial, link(i, initial))
    for _ in range(reps):
        old = spell(reg)
        actual = run(call(d, m, old), [("", head)])
        next_key = update(d, i, old)
        child = call(d, m, next_key)
        assert actual is pair(update(d, m, old), field(d, child, old))
        assert get(actual, "drdllr") is old is get(actual, "drdrr")
        assert run(next_key, uniform(i)) is spell(link(i, reg))
        # Project the path from the initial register through the uniform part.
        e = [(register(i)+pos, n) for pos, n in extend(initial, reg)]
        base = run(update(d, i, spell(initial)), uniform(i))
        assert run(base, e) is spell(link(i, reg))
        target = compare(r1, link(i, reg))
        assert target == join(initial, link(i, reg))
        # Extend from both sides by the events absent there.
        arm = uniform(i) + extend(link(i, reg), target)
        via_a = run(actual, [("drdlrrlr"+pos, n) for pos, n in arm])
        via_b = run(call(d, m, spell(initial)),
                    [("lr"+p, n) for p, n in extend(initial, r1)+extend(r1, target)])
        assert get(via_a, "drdlrr") is via_b is call(d, m, spell(target))
        assert get(via_a, "drdllr") is old
        assert rank(target) == independent(target)
        reg = target
    return rank(reg)


def controls():
    roots = [tuple(() if v else None for v in bits)
             for n in range(N+1) for bits in product(range(2), repeat=n)]
    roots.extend([link(i, link(j, ())) for i in range(N) for j in range(N)])
    for x, y in product(roots, repeat=2):
        compare(x, y)
        assert rank(join(x, y)) == independent(join(x, y))
    raw = call(d, 0, B)
    assert run(raw, [("", head)]) is pair(field(d, raw), field(d, raw, B))
    reps = 5
    maxima = [max(check_driver(i, x, reps) for x in roots) for i in range(1, N)]
    return dict(levels=N, seeds=len(roots), union_pairs=len(roots)**2,
                projected_turns=(N-1)*len(roots)*reps, turns_per_seed=reps,
                last_maxima=maxima,
                order_examples=[rank(link(i, link(1-i, ()))) for i in (0, 1)])


LEAN = r"""import Std

namespace FreeSubstitutions

-- Ranks, their strict order, and an abstract ordinal bound top.
variable {R : Type} {lt : R → R → Prop} {top : R}
abbrev Fits (R : Type) := R → Nat → Nat → Prop

def Step (lt : R → R → Prop) (Z W : Fits R) (raw : Nat → Nat → Prop) :=
  ∀ a i p, Z a i p → raw i p ∨
    ∃ b, lt b a ∧ ((∃ j, Z b (i+j+1) p) ∨ (∀ j, W b (i+j) p))

-- For a fixed ordinal block all witnesses must satisfy the bound.
-- W and Z record the thread and driver at i. The relation W need not
-- make the order effective or carry an attained minimum.
theorem block (wf : WellFounded lt) (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (Z W : Fits R) (raw : Nat → Nat → Prop) (bound : Nat → Prop)
    (step : Step lt Z W raw)
    (start : ∀ i p, raw i p → bound p)
    (cofinal : ∀ b, lt b top → ∀ i, ∃ j, ∀ p, W b (i+j) p → bound p)
    (i p : Nat) (e : Z top i p) : bound p := by
  suffices h : ∀ a, (a = top ∨ lt a top) → ∀ k, Z a k p → bound p from
    h top (.inl rfl) i e
  intro a
  induction a using wf.induction with
  | h a ih =>
    intro sub k z
    rcases step a k p z with h | ⟨b, less, alt⟩
    · exact start k p h
    have low : lt b top := by
      rcases sub with rfl | l
      · exact less
      · exact trans less l
    rcases alt with ⟨j,d⟩ | old
    · exact ih b less (.inr low) _ d
    · obtain ⟨j,t⟩ := cofinal b low k
      exact t p (old j)

def times {A : Type} (f : A → A) : Nat → A → A
  | 0 => id
  | n+1 => fun x => f (times f n x)

-- Horizontal iteration of a single ordinal shift, including at arbitrary
-- starting rank. s(r) is to represent r + omega^m.
theorem move {A : Type} (s : R → R) (f : A → A)
    (fit : R → A → Nat → Prop)
    (shift : ∀ r x p, fit (s r) (f x) p → fit r x p)
    (r : R) (x : A) (p j : Nat)
    (h : fit (times s j r) (times f j x) p) : fit r x p := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih (shift _ _ _ h)

theorem escape (p i L b : Nat) (lt : b < L)
    (live : Nat → Prop) (first : live 0)
    (thread : ∀ j, live j → L*(i+j) ≤ p+L*i+b*j)
    (next : ∀ j, live j → live (j+1) ∨
      p+L*(i+j+1) < p+L*i+b*j) : False := by
  have all (j : Nat) : live j := by
    induction j with
    | zero => exact first
    | succ j ih =>
      rcases next j ih with h | h
      · exact h
      · have le := Nat.mul_le_mul_right j (Nat.le_of_lt lt)
        rw [Nat.mul_succ, Nat.mul_add] at h
        omega
  have bad := thread (p+1) (all _)
  rw [Nat.mul_add] at bad
  have le := Nat.mul_le_mul_right (p+1) (show b+1 ≤ L from lt)
  rw [Nat.add_mul, Nat.one_mul] at le
  omega

#print axioms block
#print axioms move
#print axioms escape
end FreeSubstitutions
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(controls(), indent=2))
