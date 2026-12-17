"""Tests for guarded projections and uniform input growth."""
from collections import Counter, deque
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys


old = run_path(str(Path(__file__).resolve().parents[1] / "open-transport/trace.py"))
app, lam, pair, star, subst, I, K, omega, successors = (
    old[k] for k in "app lam pair star subst I K omega successors".split())
walk, normal = old["base"]["walk"], old["base"]["normal"]
counts = Counter()


def need(ok, why):
    if not ok:
        raise AssertionError(why)


def exposure(t):
    q = deque([(t, 0)])
    seen = {t}
    while q:
        x, h = q.popleft()
        if len(x) == 1:
            return h
        for y in successors(x) - seen:
            seen.add(y)
            q.append((y, h+1))
        counts["expanded"] += 1
    raise AssertionError("no binder")


def costs():
    for n, m in product(range(4), range(1, 10)):
        p = lam(m+1, m)
        q = lam(1, app(0, *([I]*m)))
        key = pair(p, q)
        need(normal(key), "guard normality")
        spine = 0
        for _ in range(n):
            spine = app(1, spine)
        numeral = lam(2, spine)
        for z in (I, pair(omega, K)):
            template = lam(1, app(0, I, I, key, lam(2, app(0, app(1, z)))))
            raw = subst(template[0], numeral)
            need(exposure(raw) >= m, "early binder")
            need(exposure(app(lam(m, z), *([I]*m))) == m, "dummy cost")
            counts["guards"] += 1


def advance(t, h):
    for _ in range(h):
        t = star(t)
    return t


def iterate(o, x, n):
    for _ in range(n):
        x = o(x)
    return x


def nodes(t):
    return sum(1 for _ in walk(t))


def longest(t, tag):
    top = 0
    for _, v in walk(t):
        k = 0
        while isinstance(v, tuple) and len(v) == 2 and v[0] == app(omega, tag):
            v = v[1]
            k += 1
        top = max(top, k)
    return top


def chains():
    for tag, f in product((I, K, omega), (lambda x: x, lambda x: pair(x, I),
                                         lambda x: pair(x, x), lambda x: app(omega, x))):
        def wrap(x):
            return app(omega, tag, x)

        d = lam(1, wrap(app(0, 0)))
        a = app(d, d)
        v = lam(2, f(app(1, 1, wrap(0))))
        m = app(v, v, 0)
        for i, h in product((0, 1, 2, 5, 12, 25), range(6)):
            ai = iterate(wrap, a, i)
            left = advance(app(v, v, ai), h)
            exterior = advance(m, h)
            core = advance(a, h)
            need(left == subst(exterior, iterate(wrap, core, i)), "inert substitution")
            old_slot = advance(ai, h)
            need(any(t == old_slot for _, t in walk(left)), "survival")
            c = nodes(exterior) + nodes(core) + nodes(app(omega, tag))
            for u in (I, K, omega):
                j = longest(left, u)
                need(j <= c+(i if tag == u else 0), "frame bound")
                if tag == u:
                    need(j >= i, "no old chain")
                counts["tag_checks"] += 1
            counts["developments"] += 1


STDIN = r"""import FrontierResearch.Directed.Budget
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget

theorem slack {A : Type} {p t r : T A} {b : T (Option A)} {i : Nat}
    (hi : Rounds i p t) (hr : Red r t) (hf : Rounds 2 r (lam b)) :
    ∃ w, Rounds (i+2) p (lam w) := by
  obtain ⟨v,hv,hrv⟩ := rectangle hf hr
  obtain ⟨_,hb⟩ := count hrv
  obtain ⟨w,e,_⟩ := binder hb
  exact ⟨w, e ▸ append hi hv⟩

theorem spread {hit : Nat → Prop} {pair : Nat → Prop}
    (turn : ∀ i, hit i → hit (i+1))
    (next : ∀ i, pair i → pair (i+1) ∨ hit (i+2))
    (cap : ∃ h, ∀ i, h ≤ i → ¬hit i)
    (gap : ∃ h, ∀ i, h ≤ i → ¬pair i) :
    (∀ i, ¬hit i) ∧ ¬pair 0 := by
  have exit (j : Nat) : ¬hit j := by
    intro hj
    obtain ⟨h,hs⟩ := cap
    have a (k : Nat) : hit (j+k) := by
      induction k with
      | zero => exact hj
      | succ n ih => exact turn _ ih
    exact hs (j+h) (by omega) (a h)
  refine ⟨exit,?_⟩
  intro start
  obtain ⟨h,hs⟩ := gap
  have allPairs (j : Nat) : pair j := by
    induction j with
    | zero => exact start
    | succ i ih => exact (next i ih).resolve_right (exit _)
  exact hs h (Nat.le_refl h) (allPairs h)

#print axioms slack
#print axioms spread
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        costs()
        chains()
        print(json.dumps(counts, sort_keys=True))
    else:
        raise SystemExit("usage: trace.py [--stdin]")
