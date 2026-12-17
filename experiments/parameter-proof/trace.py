"""Finite checks on literal beta terms. The two-colour list preselects one winner."""
from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs/trace.py"))
var, lam, app, sub, step, at, I = (
    beta[k] for k in "var lam app sub step at I".split())
a, d, f, g, t, x, y, z = map(var, "adfgtxyz")
tags = [lam("x y", x), lam("x y", y)]
om = app(beta["omega"], beta["omega"])


@cache
def parallel(u):
    if u.normal:
        return frozenset([u])
    if u.op == "lam":
        return frozenset(lam(u.x, v) for v in parallel(u.y))
    assert u.op == "app"
    out = {app(a, b) for a in parallel(u.x) for b in parallel(u.y)}
    if u.x.op == "lam":
        out.update(sub(a, u.x.x, b) for a in parallel(u.x.y) for b in parallel(u.y))
    return frozenset(out)


def steps(u, count):
    for _ in range(count):
        u = step(u)
    return u


def stagger(n):
    c0 = app(I, tags[0])
    alias = app(lam("u", tags[0]), tags[1])
    walk = [c0] + [tags[0], alias, tags[0], c0]*n
    half = lam("d", app(om, c0, app(d, d)))
    fixed = app(half, half)
    old = app(I, fixed)
    left = [old, fixed, app(om, c0, fixed)]
    right = [app(om, c0, old), left[-1]]
    for c, u in zip(walk, walk[1:] + walk[-1:]):
        # Only one of the neighbours need move. Keep both arms' lengths.
        target = c if c is u else tags[0]
        left = [app(om, k, p) for k, p in zip([c, target, target], left)]
        right = [app(om, k, p) for k, p in zip([u, target], right)]
        assert left[-1] is right[-1]
        assert app(om, u, left[0]) is right[0]
        for path in [left, right]:
            for start, end in zip(path, path[1:]):
                assert not start.free and end in parallel(start)
    return len(walk)


@cache
def numeral(n):
    body = var("p")
    for _ in range(n):
        body = app(var("h"), body)
    return lam("h p", body)


def norm(q):
    if q.normal:
        return q
    if q.op == "lam":
        return lam(q.x, norm(q.y))
    # Head steps first, to avoid evaluating a losing branch.
    h = q
    while h.op == "app":
        h = h.x
    if h.op == "lam":
        return norm(step(q))
    return app(norm(q.x), norm(q.y))


def install(winner, num):
    succ = lam("h p", app(var("h"), app(t, var("h"), var("p"))))
    flip = lam("u", app(var("u"), tags[1], tags[0]))
    colour = app(t, flip, tags[0])
    # E and D are normal at a variable t. Losing D reduces to Omega A_i.
    wait = app(t, I, I, beta["omega"], beta["omega"])
    select = [lam("u", num) if k == winner else wait for k in range(2)]
    output = app(colour, *select, colour)
    fg = app(f, f, g)
    gf = app(g, f, g)
    front = lam("f g t y z", app(fg, t, app(a, colour),
                                  app(fg, succ, y, app(gf, succ), z)))
    back = lam("f g t", app(fg, succ, app(a, output), app(gf, succ), app(gf, t)))
    assert front.normal and back.normal
    F, G = (app(q, front, back) for q in [front, back])

    def tail(k):
        return app(G, numeral(k))

    def stage(k, payload, end):
        return app(F, numeral(k), app(a, payload), end)

    def start(k, payload):
        return stage(k, payload, tail(k))

    def trace(payload, levels, switch):
        q = app(om, lam("a", start(0, payload)))
        assert not q.free
        for k in range(levels):
            path = "rd" + "rl"*k
            assert beta["get"](q, path) is start(k, payload)
            if k == switch:
                assert payload is tags[k % 2] and k % 2 == winner
                q = at(q, path+"r", lambda p: steps(p, 3))
                payload = num
            else:
                q = at(q, path, lambda p: steps(p, 5))
                q = at(q, path+"lr", norm)
            for rel in ["rlllr", "rlrr", "rllr"]:
                q = at(q, path+rel, norm)
            want = stage(k, tags[k % 2], app(start(k+1, payload), tail(k)))
            assert beta["get"](q, path) is want
        return q

    # A failed back keeps its final normal tag in this test.
    bad = 1 - winner
    q = steps(tail(bad), 3)
    raw = beta["get"](q, "llrr")
    while raw.x is not om:
        raw = step(raw)
    assert app(raw.x, norm(raw.y)) is app(om, tags[bad])
    assert parallel(app(om, tags[bad])) == {app(om, tags[bad])}
    return trace


def cones(n):
    count = 0
    for w, k in product(range(2), range(n)):
        num = numeral(k+2)
        trace = install(w, num)
        target = trace(num, 2*n, -1)
        assert trace(tags[w], 2*n, 2*k+w) is target
        count += 1
    return count


LEAN = r"""import FrontierResearch.Directed.Budget
namespace Stagger
open FrontierResearch T Directed.Budget
variable {A : Type} {i r s : Nat} {x y c d : T A}

def Joint (r s : Nat) (x y : T A) : Prop :=
  ∃ w, Rounds r x w ∧ Rounds s y w

theorem ap (p : Rounds i c d) (q : Rounds i x y) :
    Rounds i (app c x) (app d y) := by
  induction p generalizing x with
  | done => cases q; exact .done
  | more a _ ih =>
    cases q with
    | more b h => exact .more (.app a b) (ih h)

theorem same (x : T A) : Joint r s x x :=
  ⟨x, pad .done (Nat.zero_le r), pad .done (Nat.zero_le s)⟩

theorem both (p : Joint r s c d) (q : Joint r s x y) :
    Joint r s (app c x) (app d y) := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,e,f⟩ := q
  exact ⟨_,ap a e, ap b f⟩

def F (H c x : T A) := app (app H c) x

theorem transport (H : T A) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (base : Joint r s x (F H c x)) (path : Beta c d) :
    ∃ y, Beta y x ∧ Joint r s y (F H d y) := by
  let Good := fun c => ∃ y, Beta y x ∧ ∀ t, Joint r s c t → Joint r s y (F H t y)
  have lift : ∀ {c y}, Beta y x → Joint r s y (F H c y) → Good c := by
    intro c y e p
    refine ⟨F H c y, ?_, fun t u => both (both (same H) u) p⟩
    obtain ⟨w,a,b⟩ := p
    exact (erase b).sound.trans ((erase a).sound.symm.trans e)
  have fwd : ∀ {u v}, Red u v → Good u → Good v := by
    intro u v h
    induction h with
    | refl => exact id
    | step a _ ih =>
      rintro ⟨y,e,g⟩
      exact ih (lift e (g _ ⟨_,pad (.more a .done) hr,pad .done (Nat.zero_le _)⟩))
  have bwd : ∀ {u v}, Red u v → Good v → Good u := by
    intro u v h
    induction h with
    | refl => exact id
    | step a _ ih =>
      intro k
      obtain ⟨y,e,g⟩ := ih k
      exact lift e (g _ ⟨_,pad .done (Nat.zero_le _),pad (.more a .done) hs⟩)
  obtain ⟨_,a,b⟩ := churchRosser.mp path
  obtain ⟨y,e,g⟩ := bwd b (fwd a (lift .refl base))
  exact ⟨y,e,g d (same d)⟩

#print axioms transport
end Stagger
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(dict(staggered_pairs=stagger(2), directed_targets=cones(6)),
                         indent=2))
