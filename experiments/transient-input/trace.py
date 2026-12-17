"""Variable arguments in beta reducts. No assertion about unbounded search."""
from functools import cache
import json
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs/trace.py"))
var, lam, app, sub, I = (
    beta[k] for k in "var lam app sub I".split())
sys.setrecursionlimit(6000)
p, q, b, t, w, v, r, d, z, m, n, h, a = map(var, "pqbtwvrdzmnha")
K = lam("j l", var("j"))
E = lam("j l", var("l"))
delta = lam("l", app(var("l"), var("l")))
omega = app(delta, delta)

# The extra divergent payload stays inside the state.
J = lam("b t w d", app(d, app(b, E, K), t, w))
Q = lam("n h", app(n, lam("b t w", app(b, app(h, h, t),
                                         lam("a c", app(h, h, app(h, a)))))))
R = lam("r q v n", app(q, n, app(r, r, q, v, app(n, J))))
assert all(u.normal and not u.free for u in [R, Q, J])


def state(x):
    return lam("d", app(d, K, x, omega))


def power(seed, depth):
    return app(seed, *([J]*depth))


def continuation(start, k, end):
    assert 0 <= start <= k
    for j in reversed(range(start, k)):
        end = app(Q, power(state(z), j), end)
    return end


@cache
def weak(u):
    if u.op != "app" or u is omega:
        return u
    op = weak(u.x)
    if op.op == "lam":
        return weak(sub(op.y, op.x, u.y))
    return app(op, u.y)


@cache
def read(u):
    # This selects actual beta paths, leaving literal Omega untouched.
    u = weak(u)
    if u is omega or u.op == "var":
        return u
    if u.op == "lam":
        return lam(u.x, read(u.y))
    return app(read(u.x), read(u.y))


def second(x):
    return lam("a c", app(x, x, app(x, a)))


def pairs(x):
    return app(x, x, app(x, second(x)))


def controls(limit):
    yes = []
    for k in range(limit+1):
        mk = power(state(z), k)
        assert read(mk) is lam("d", app(d, E if k % 2 else K, z, omega))
        constant = read(continuation(0, k, h))
        assert constant.normal and "h" in constant.free
        if "z" not in constant.free:
            yes.append(k)
        for point in [h, app(p, read(mk))]:
            result = read(continuation(0, k, point))
            expected = app(point, point, z) if k % 2 else point
            for _ in range(k//2):
                expected = pairs(expected)
            assert result is expected
            assert ("z" in result.free) == (point is not h or k % 2 == 1)
        if k:
            # A different alternating test. At even lengths the pair
            # (x K, lambda p.p x z) cancels. No suffix from 1 drops z.
            full = suffix = h
            for j in reversed(range(k)):
                full = lam("p", app(p, full, z)) if j % 2 else app(full, K)
                if j == 1:
                    suffix = full
            if k >= 2:
                assert "z" in read(suffix).free and read(suffix).normal
            if k % 2 == 0:
                assert read(full) is h
    assert yes == list(range(0, limit+1, 2))
    return dict(through=limit, erasing_at_constant=yes)


@cache
def successors(u):
    if u.op == "var":
        return frozenset()
    if u.op == "lam":
        return frozenset(lam(u.x, r) for r in successors(u.y))
    out = {app(v, u.y) for v in successors(u.x)}
    out.update(app(u.x, v) for v in successors(u.y))
    if u.x.op == "lam":
        out.add(sub(u.x.y, u.x.x, u.y))
    return frozenset(out)


def reach(u, limit):
    found = {u}
    fringe = {u}
    for _ in range(limit):
        fringe = {next_u for cur in fringe for next_u in successors(cur)} - found
        found.update(fringe)
    return found


def paths(depth):
    y = var("y")
    horizon = depth + depth % 2
    end = app(p, power(state(y), horizon))
    products = [continuation(j, horizon, end) for j in range(horizon+1)]
    target = read(products[0])
    assert "y" in target.free and "z" not in target.free
    tags = [I, K, app(I, omega)]
    ops = {}
    for tag in tags:
        for u in reach(app(R, R, Q, tag), depth):
            assert u not in ops
            ops[u] = tag
    visible = 0
    depths = set()
    checked = 0
    for tag in tags:
        @cache
        def interpret(u):
            if "m" not in u.free:
                return u
            if u is m:
                return m
            if u.op == "lam":
                return lam(u.x, interpret(u.y))
            assert u.op == "app"
            if u.x in ops:
                assert ops[u.x] is tag
                j, arg = 0, u.y
                while arg is not m:
                    assert arg.op == "app" and arg.y is J
                    j, arg = j+1, arg.x
                depths.add(j)
                return products[j]
            return app(interpret(u.x), interpret(u.y))

        for u in reach(app(R, R, Q, tag, m), depth):
            view = interpret(u)
            assert read(sub(view, 'm', state(z))) is target
            checked += 1
            visible += int("m" in view.free)
    return dict(depth=depth, horizon=horizon, tags=len(tags), operators=len(ops),
                endpoints=checked, outside_sites_present=visible,
                generations=sorted(depths))


LEAN = r"""import FrontierResearch.Directed.Budget
import FrontierResearch.Factor

namespace Transient
open FrontierResearch T Factor WeakHead Directed.Budget
local infixl:70 " ∙ " => T.app
variable {A : Type} {m n : T A} {i : Nat} {b d : T (Option A)}

theorem keep (p : Path m (lam b)) (h : Rounds i m (lam d)) : Rounds i b d := by
  obtain ⟨t,u,v⟩ := Directed.Budget.factor h
  clear h
  generalize e : lam b = l at p
  induction p generalizing t with
  | refl =>
    cases e
    cases u with
    | refl =>
      obtain ⟨_,eq,r⟩ := innerLam v
      cases eq
      exact r
    | step s => cases s
  | step s _ ih =>
    cases u with
    | refl =>
      cases s <;> obtain ⟨_,_,e',_,_⟩ := innerApp v <;> cases e'
    | step a q =>
      cases s.det a
      exact ih t q v e

def call (r : T (Option A)) (q v : T A) := lam r ∙ lam r ∙ q ∙ v

theorem spend {r : T (Option A)} {q v : T A}
    (hr : normal r = true) (hq : normal q = true)
    (body : T A → T (Option A))
    (route : ∀ w, Path (sub (plug (lam r)) r ∙ q ∙ w) (lam (body w)))
    (h : Rounds i (call r q v) (lam d)) :
    ∃ j w, i = j+1 ∧ Red v w ∧ Rounds j (body w) d := by
  induction i generalizing v with
  | zero => cases h
  | succ k ih =>
    cases h with
    | more a t =>
      cases a with
      | app f g =>
        cases f with
        | app s e =>
          rw [normalRigid hq e] at t
          have hl : normal (lam r) = true := hr
          cases s with
          | app x y =>
            rw [normalRigid hl x, normalRigid hl y] at t
            obtain ⟨_,w,hk,u,v'⟩ := ih t
            exact ⟨k,w,rfl,.step g u,pad v' (by omega)⟩
          | root x y =>
            rw [normalRigid hr x, normalRigid hl y] at t
            exact ⟨k,_,rfl,.step g .refl,keep (route _) t⟩

def halfBody : T (Option A) :=
  let r : T (Option (Option (Option (Option A)))) := var (some (some (some none)))
  let q := var (some (some (none : Option (Option A))))
  let t := var (some (none : Option (Option (Option A))))
  let state := lam (var none ∙ I ∙ var (some none))
  lam (lam (lam (q ∙ I ∙ var none ∙ (r ∙ r ∙ q ∙ t ∙ state))))

def opened (q w : T A) :=
  ren some q ∙ I ∙ var none ∙
    (call halfBody (ren some q) (ren some w) ∙ lam (var none ∙ I ∙ var (some none)))

theorem fired {q v : T A} (hq : normal q = true)
    (h : Rounds i (call halfBody q v) (lam d)) :
    ∃ j w, i = j+1 ∧ Red v w ∧ Rounds j (opened q w) d := by
  apply spend rfl hq _ _ h
  intro w
  apply Path.step (.left .root)
  apply Path.step .root
  simp only [halfBody,opened,I,call,sub,plug,ren,up,Option.map,subRen,renRen]
  rw [show sub (fun x => var (some x)) q = ren some q from
      (renSub q var some).symm.trans (by rw [subId])]
  exact .refl

#print axioms spend
#print axioms fired
end Transient
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(dict(control=controls(18), paths=paths(9)), indent=2))
