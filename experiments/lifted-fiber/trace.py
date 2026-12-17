"""Finite checks for the projected fiber. No equality oracle."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys


base = run_path(str(Path(__file__).resolve().parents[1] / "fixed-endpoint/trace.py"))
app, lam, lift, one, walk, redex, star, normal, pair, I, K, omega = (
    base[key] for key in "app lam lift one walk redex star normal pair I K omega".split())
counts = Counter()
o = lam(1, app(0, 0))
xhalf = lam(1, app(omega, app(0, 0)))
X = app(xhalf, xhalf)
T = lam(1, pair(X, app(0, 0)))
V = app(T, T)
N = lam(1, app(0, I))


def need(ok, reason):
    if not ok:
        raise AssertionError(reason)


def drive(t, steps):
    for _ in range(steps):
        t = star(t)
    return t


def grow(t, n=1):
    for _ in range(n):
        t = app(omega, t)
    return t


def prefix(xs, tail=V):
    for x in reversed(xs):
        tail = pair(x, tail)
    return tail


def head(t, n):
    for _ in range(n):
        p, h = (), t
        while not redex(h):
            need(isinstance(h, tuple) and len(h) == 2, "early stop")
            p, h = p+(0,), h[0]
        t = one(t, p)
        counts["head_steps"] += 1
    return t


def forest(state, d, u, v, b, t, y):
    args = (*d, u, v, b, t)
    return app(d[state], *args, y, app(d[2+state], *args))


def anchor(d, u, v):
    t = forest(0, tuple(lift(x, 1) for x in d), lift(u, 1), lift(v, 1),
               0, N, app(0, pair(K, I)))
    return pair(u, pair(v, lam(1, t)))


def generator(j, front):
    # Use a finite normal dispatcher in state 1.
    n = 11 if front else 9
    d = tuple(range(n-1, n-6, -1))
    u, v, b, t = range(n-6, n-10, -1)
    s = lam(1, app(t+1, 0, I))
    args = (*d, u, v, b, t)
    if front:
        p = pair(K, I) if j == 0 else app(t, I, K, t)
        child = forest(1, d, u, v, b, s, 1)
        body = app(d[j], *args, app(b, p), app(child, 0))
    else:
        q = pair(I, anchor(d, app(d[4], d[4], u), v)) if j == 0 else app(t, I, I, t)
        child = forest(1, d, u, v, b, s, app(b, q))
        body = app(child, app(d[2+j], *args))
    return lam(n, body)


def registers():
    d = tuple(generator(j, h) for h in (True, False) for j in range(2)) + (o,)
    need(all(normal(g) for g in d), "generator")
    for g in range(1, 7):
        args = [I]*(g-1)
        half = lam(g, app(omega, app(0, *args, 0)))
        seed = app(half, *args, half)
        for k in range(5):
            u = grow(seed, k)
            cur = u
            for _ in range(g):
                choices = {one(cur, p) for p, w in walk(cur) if redex(w)} - {cur}
                need(len(choices) == 1 and star(cur) in choices, "serial")
                cur = choices.pop()
                counts["serial_steps"] += 1
            need(cur == grow(u), "advance")
            # b is the sole free letter. Compare the whole two expansions.
            right = forest(0, d, u, V, 0, N, app(0, pair(K, I)))
            left = forest(0, d, u, V, 0, N, app(0, pair(I, anchor(d, grow(u), V))))
            need(head(left, 11) == app(right[0], head(right[1], 9)), "anchor link")
            counts["anchor_links"] += 1
    for i in range(1, 13):
        num = lam(1, app(0, *([I]*(i+1))))
        t = app(num, I, K, num)
        for _ in range(i+3):
            need(sum(redex(w) for _, w in walk(t)) == 1, "shortcut")
            t = star(t)
            counts["prefix_steps"] += 1
        need(t == app(K, num), "unpaid step")

def stream():
    for m, p in product(range(1, 6), range(1, 5)):
        xs = [X]*m
        need(prefix(xs) == unfold(V, m), "literal fields")
        for n in range(1, 9):
            xs = [*xs[1:], grow(xs[0], p)]
            q = p*((n+m-1)//m)
            need(grow(X, q) in xs, "longest field")
            # Actual left reductions. At most m root unfoldings and
            # exactly q advances inside every occurrence of the generator.
            left = drive(V, min(q, m))
            if q < m:
                left = unfold(left, m, q)
            else:
                left = finish(left, m, q-m)
            right = prefix([extend(x, q) for x in xs], app(drive(T, q), drive(T, q)))
            need(left == right, "synchronized terms")
            counts["stream_joins"] += 1


def extend(x, q):
    target = grow(X, q)
    for _ in range(q+1):
        if x == target:
            return x
        x = star(x)
    raise AssertionError("no field join")


def unfold(t, n, start=0):
    for k in range(start, n):
        t = one(t, (0, 1)*k)
    return t


def finish(t, m, b):
    if m:
        x, tail = t[0][0][1], t[0][1]
        need(t == pair(x, tail), "visible pair")
        return pair(drive(x, b), finish(tail, m-1, b))
    # Keep the outer self-application frozen.
    return app(drive(t[0], b), drive(t[1], b))


def costs():
    for n in range(1, 6):
        for r in product(range(6), repeat=n):
            for b, l in [(1, 2), (2, 1), (5, 2), (13, 3)]:
                if sum(r)*l >= n*b:
                    continue
                weights = []
                for i in range(n):
                    u = r[i:]+r[:i]
                    weights.append(max(l*sum(u[:j+1])-j*b for j in range(n)))
                drops = [weights[i]+b-l*r[i]-weights[(i+1) % n] for i in range(n)]
                need(min(drops) >= 0 and max(drops) > 0, "cycle descent")
                need(all(w >= l*z for w, z in zip(weights, r)), "entry price")
                counts["ties"] += drops.count(0)
                counts["accepted_cycles"] += 1


STDIN = r"""import FrontierResearch.Directed.Budget
open FrontierResearch FrontierResearch.Directed.Budget
-- Does a tied minimum imply a strictly descending natural tie rank?
example {S : Type} (hit : S → Nat → Nat → Prop)
    (w r rank : S → Nat) (b l : Nat) (hb : 0 < b)
    (cost : ∀ s, l * r s ≤ w s)
    (lower : ∀ s k e, hit s k e → b*k ≤ l*e + l*r s)
    (follow : ∀ s k e, hit s k e →
      ∃ t f, hit t (k+1) f ∧
       ((l*f ≤ l*e + l*r s ∧
           (l*r s + w t < b + w s ∨
             (l*r s + w t ≤ b + w s ∧ rank t < rank s))) ∨
        l*f + w t ≤ l*e + l*r s)) :
    ∀ s k e, ¬hit s k e := by
  let m := fun s k e => l*e + w s - b*k
  suffices ∀ n j s k e, m s k e = n → rank s = j → ¬hit s k e from
    fun s k e => this _ _ s k e rfl rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j
    induction j using Nat.strongRecOn with
    | ind j ij =>
      intro s k e eq er hs
      obtain ⟨t,f,ht,hh⟩ := follow s k e hs
      have hs' := lower s k e hs
      have ht' := lower t (k+1) f ht
      have cs := cost s
      have ct := cost t
      have h : m t (k+1) f < n ∨
          (m t (k+1) f = n ∧ rank t < j) := by
        simp only [m, Nat.mul_succ] at eq ht' ⊢
        omega
      rcases h with h|⟨h,k'⟩
      · exact ih _ h _ t _ f rfl rfl ht
      · exact ij _ k' t _ f h rfl ht

-- Reverse orientation of the step used at the comparison.
example {A : Type} {q layer y : T A} {r e : Nat}
    (a : Compare r layer q) (b : Compare e q y) :
    Compare (r+e) layer y := a.right b
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        registers()
        stream()
        costs()
        print(json.dumps(counts, sort_keys=True))
    else:
        raise SystemExit("usage: trace.py [--stdin]")
