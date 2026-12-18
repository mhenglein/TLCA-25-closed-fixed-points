"""Compare literal transport against the stated cycle bounds and seed equations."""

import json
import sys
from itertools import product
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parents[1]
PREFIX = run_path(str(base / "nested-cuts/trace.py"))["LEAN"].split("def half")[0]
LEAN = PREFIX + r"""
theorem shift (s : A → T B) (m : T A) :
    sub (up s) (ren some m) = ren some (sub s m) := by
  rw [subRen,renSub]; rfl

def growHalf : T A :=
  let r : T (Option (Option (Option (Option A)))) := var (some (some (some none)))
  let q : T (Option (Option (Option (Option A)))) := var (some (some none))
  let l : T (Option (Option (Option (Option A)))) := var (some none)
  let k : T (Option (Option (Option (Option A)))) := var none
  lam (lam (lam (lam (q ·ₗ J ·ₗ I ·ₗ I ·ₗ I ·ₗ
    (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ k ·ₗ (r ·ₗ r ·ₗ q ·ₗ l ·ₗ (l ·ₗ l ·ₗ k)))))))

def carry (F k l : Closed) : Closed :=
  growHalf ·ₗ growHalf ·ₗ dataTerm (tested (compile F)) ·ₗ l ·ₗ k

theorem openCarry (F k l : Closed) :
    Red (carry F k l) (F ·ₗ k ·ₗ carry F (l ·ₗ l ·ₗ k) l) := by
  let p := tested (compile F)
  let q : Closed := dataTerm p
  have de : Red (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I) F :=
    .trans (decodeRed p) (.trans (.app forceSKI (compileRed F)) fire)
  unfold carry
  apply Red.trans (Red.app (Red.app (Red.app fire .refl) .refl) .refl)
  simp only [sub, plug, up]
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  simp only [sub, ren, plug, up]
  apply Red.trans (Red.app fire .refl)
  simp only [sub, plug, up, cancel, shift]
  apply Red.trans fire
  simp only [sub, plug, cancel]
  exact .trans (.app (test p) (.app (.app de .refl) .refl)) fire

def liftHalf : T A :=
  let r : T (Option (Option (Option A))) := var (some (some none))
  let q : T (Option (Option (Option A))) := var (some none)
  let k : T (Option (Option (Option A))) := var none
  lam (lam (lam (q ·ₗ J ·ₗ I ·ₗ I ·ₗ I ·ₗ
    (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ k ·ₗ (r ·ₗ r ·ₗ q ·ₗ lam (ren some k))))))

def lifts (F k : Closed) : Closed :=
  liftHalf ·ₗ liftHalf ·ₗ dataTerm (tested (compile F)) ·ₗ k

theorem openLifts (F k : Closed) :
    Red (lifts F k) (F ·ₗ k ·ₗ lifts F (lam (ren some k))) := by
  let p := tested (compile F)
  let q : Closed := dataTerm p
  have de : Red (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I) F :=
    .trans (decodeRed p) (.trans (.app forceSKI (compileRed F)) fire)
  unfold lifts
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  simp only [sub, plug, up, ren]
  apply Red.trans (Red.app fire .refl)
  simp only [sub, ren, plug, up]
  apply Red.trans fire
  simp only [sub, plug, cancel, up]
  exact .trans (.app (test p) (.app (.app de .refl) .refl)) fire

#print axioms openCarry
#print axioms openLifts
end ReturnChecks
"""

if sys.argv[1:] == ["--stdin"]:
    print(LEAN, end="")
    sys.exit(0)
if sys.argv[1:] or not __debug__:
    raise SystemExit("run without parameters or with --stdin, assertions enabled")

syntax = run_path(str(base / "crossing-costs/trace.py"))
var, lam, app, sub, step, at, I, K = (
    syntax[k] for k in "var lam app sub step at I L".split())
d, b, r, c = map(var, "d b r c".split())
half = lam("d", app(d, d))
off = app(half, half)
zero = lam("r b", app(off, app(r, r, b)))
inf = lam("r b a", app(r, r, b))


def prefix(t, n):
    for _ in range(n):
        t = lam("a", t)
    return t


def seeds():
    count = 0
    for value in (I, K, off, app(off, I, off), app(inf, inf, off)):
        x, y = app(zero, zero, value), app(inf, inf, value)
        assert step(step(x)) is app(off, x)
        assert step(step(y)) is prefix(y, 1)
        assert step(step(step(app(y, value)))) is y
        # A replay of a mark applied to j arguments. Use an extra two binders.
        for j in range(15):
            replay = app(prefix(c, j + 2), *([value] * j))
            for _ in range(j):
                replay = step(replay)
            assert replay is prefix(c, 2)
            assert sub(replay, "c", y) is prefix(y, 2)
            count += 1
    return count


def edge(weight, bound):
    # Fill the exposed state by x. At the endpoint there must be a suffix
    # mark up to the bound, or a prefix of bound+1 stutters with no such mark.
    x = app(zero, zero, I)
    q, open_q = x, c
    for _ in range(weight):
        q, open_q = app(off, q), app(off, open_q)
    for j in range(bound + 1):
        if q is x:
            assert open_q is c
            return j
        assert q.x is open_q.x is off
        q, open_q = q.y, open_q.y
    return None


def graphs():
    cases = cycles = 0
    for p in (1, 2, 3):
        for m, s in product((1, 2), repeat=2):
            bound = p * m * s
            assert all(edge(r, bound) == (r if r <= bound else None)
                       for r in range(bound + 3))
            # One possible predecessor per state. Compare full cycles to the
            # prefix-truncated edge test. Also check the position offsets.
            for graph in product(range(p), repeat=p):
                for weights in product((0, 1, 2, 3, bound, bound + 1), repeat=p):
                    cases += 1
                    chain = []
                    i = 0
                    while i not in chain:
                        chain.append(i)
                        i = graph[i]
                    loop = chain[chain.index(i):]
                    total = sum(weights[k] for k in loop)
                    direct = total == len(loop) * m * s
                    offset = 0
                    for k in loop:
                        offset += m*s - weights[k]
                    via_bound = offset == 0 and all(weights[k] <= bound for k in loop)
                    assert direct == via_bound
                    cycles += direct
    return cases, cycles


g, k = graphs()
print(json.dumps(dict(seed_applications=seeds(), weighted_traces=g,
                      matching_traces=k), sort_keys=True))
