"""Enumerate alternative developments across a delayed code release."""
from functools import cache
from pathlib import Path
from runpy import run_path
import json
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs/trace.py"))
var, lam, app, sub, step, I = (beta[k] for k in "var lam app sub step I".split())


@cache
def parallel(t):
    if t.op == "var":
        return {t}
    if t.op == "lam":
        return {lam(t.x, v) for v in parallel(t.y)}
    out = {app(x, y) for x in parallel(t.x) for y in parallel(t.y)}
    if t.x.op == "lam":
        out.update(sub(v, t.x.x, y) for v in parallel(t.x.y) for y in parallel(t.y))
    return out


def chain(h):
    t = I
    for i in range(h):
        t = lam("ignore"+str(i), t)
    return app(t, *([I]*h))


def trial(h):
    x, z, d = map(var, ("arg", "tag", "self"))
    half = lam("self keep", app(d, d))
    y = app(half, half)
    a = lam("tag", app(z, half, half))
    m = app(lam("arg", app(chain(h), app(I, x))), app(I, a))
    spine = app(chain(h), a)
    assert a.normal and step(step(app(a, I))) is y
    assert spine in parallel(m)

    # Canonical spine. Before A the only choice is idle or the head.
    v = spine
    for _ in range(h+1):
        assert v.op == "app" and parallel(v) == {v, step(v)}
        v = step(v)
    assert v is a

    before, after = {m}, set()
    activation = None
    paid, prepared = 0, len(before)
    for r in range(1, h+8):
        after = {q for u in after for q in parallel(u)}
        for op in before:
            if op.op == "lam":
                if activation is None:
                    activation = r
                after.update(sub(w, op.x, I) for w in parallel(op.y))
        before = {n for op in before for n in parallel(op)}
        if r == h:
            prepared = len(before)
        # Independently compare using only head steps on the growing call Y
        # and head steps to a common reduct on the other side.
        if after:
            assert r >= h+2
            targets = {y}
            v = y
            for _ in range(r-h):
                v = lam("keep", v)
                targets.add(v)
            for u in after:
                v = u
                for _ in range(32):
                    if v in targets:
                        break
                    assert v.op == "app"
                    v = step(v)
                assert v in targets
                paid += 1
    assert activation == h+2
    # Show the spine can be bypassed literally. Work under the binder
    # before contracting the outside application, then consume the code.
    assert m is not spine
    if h:
        t = m
        for _ in range(h+2):
            t = beta["at"](t, "ld", step)
        t = beta["at"](t, "r", step)
        assert t is not spine and step(t) is a
    else:
        assert a in parallel(m)
    return dict(first_activation=activation, endpoints=paid, before_at_h=prepared)


def budgets():
    # Keep (unspent price, current reverse price, total serial charges).
    checked = 0
    for initial in range(6):
        states = {(0, initial, 0)}
        for depth in range(1, 13):
            new = set()
            for r, b, total in states:
                r += b
                new.add((r, b, total))
                for next_b in range(5):
                    for delay in range(3):
                        h = next_b**2 + delay
                        if h <= r:
                            new.add((r-h, next_b, total+h))
            states = new
            for r, b, total in states:
                assert r+total <= (initial+depth)**2
                assert b <= initial+depth
                checked += 1
    return checked


LEAN = r"""import FrontierResearch.Directed.Delay

namespace Guard
open FrontierResearch T Factor Directed Directed.Budget Directed.Delay
local infixl:70 " ·ₗ " => T.app
variable {i j : Nat} {m y a u : Closed} {t : T (Option Empty)}

def spine (h : Nat) (a : Closed) := chain h (suspend h I) ·ₗ a

theorem consume (h : Nat) (n : normal a = true) (d : Rounds i (spine h a) (lam t)) :
    ∃ k, i = k+h ∧ Rounds k (I ·ₗ a) (lam t) := by
  induction h generalizing i with
  | zero => exact ⟨i,rfl,d⟩
  | succ h ih =>
    unfold spine at d
    rw [chain,suspend] at d
    have tickI := ((tick (suspendNormal h (m := I) rfl)).spine h).arg n
    obtain ⟨k,g,p⟩ := tickI.spend d
    obtain ⟨l,e,q⟩ := ih p
    exact ⟨l,by omega,q⟩

theorem credit (h : Nat) (n : normal a = true)
    (prep : Red m (spine h a)) (decode : Red (a ·ₗ I) y)
    (p : Rounds i m (lam t)) (q : Rounds j (lam t ·ₗ I) u) :
    ∃ k, i+j = k+h ∧ Compare k y u := by
  obtain ⟨v,z,g⟩ := rectangle p prep
  obtain ⟨c,hc⟩ := count g
  obtain ⟨t',rfl,_⟩ := Budget.binder hc
  obtain ⟨k,e,z'⟩ := consume _ n z
  have head : Compare k (I ·ₗ a ·ₗ I) (lam t ·ₗ I) :=
    ⟨_,Budget.map (fun x => x ·ₗ I) (fun l => .app l (.refl _)) z',.app g .refl⟩
  have tail : Compare j (lam t ·ₗ I) u := ⟨_,q,.refl⟩
  refine ⟨k+j,by omega,(head.right tail).left ?_⟩
  exact (Red.app Generator.fire .refl).trans decode

#print axioms consume
#print axioms credit
end Guard
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(dict(series={str(h): trial(h) for h in (0, 1, 2, 5, 12)},
                              states=budgets()), indent=2))
