"""Literal beta mergers of two normal-code drivers. No convertibility oracle."""
from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs/trace.py"))
var, lam, app, sub, step, at, I = (
    beta[k] for k in "var lam app sub step at I".split())
p, q, s, i, v, r, d, z, n, h, k, b = map(var, "pqsivrdznhkb")
K = lam("j l", var("j"))
E = lam("j l", var("l"))
R = lam("r q v n", app(q, K, I, n, app(r, r, q, v, app(q, E, I, n))))


def pack(arg):
    return lam("s i", app(i, arg, arg, s, i))


def inner(x):
    return app(i, d, d, E, i, x)


D = lam("d s i", app(s, lam("n h", app(i, R, R, pack(d), I, h)),
                      lam("n", app(i, R, R, pack(d), K, inner(inner(n))))))
Q = pack(D)
L, U = (app(R, R, Q, tag) for tag in [I, K])
T = app(D, D, E, I)
start_T = app(Q, E, I)
eta_T = app(I, D, D, E, I)
assert all(u.normal and not u.free for u in (Q, R, D, I, K)) and I is not K


def head(u, goal, bound=40):
    for j in range(bound+1):
        if u is goal:
            return u, j
        u = step(u)
    raise AssertionError("head bound")


@cache
def opening(f, g, x):
    # g is f or the result of its first step. Leave x untouched.
    if f is g:
        return app(f, x), 0
    assert step(f) is g
    if f is T:
        a, j = head(app(g, x), app(U, app(eta_T, app(eta_T, x))))
        a = at(a, "r", step)
        a = at(a, "rr", step)
        assert a is app(U, app(T, app(T, x)))
        return a, j+2
    assert f in [L, U]
    a, j = head(app(g, x), app(L, app(f, app(start_T, x))))
    tail, m = head(app(start_T, x), app(T, x))
    a = at(a, "rr", lambda u: head(u, tail)[0])
    assert a is app(L, app(f, app(T, x)))
    return a, j+m


def finish(u, f):
    assert u.op == "app" and u.x is f
    return opening(f, step(f), u.y)[0]


def join():
    left, l = opening(L, step(L), z)
    right, u = opening(U, step(U), z)
    left = at(left, "rr", lambda x: finish(x, T))
    right = at(right, "r", lambda x: finish(x, U))
    assert left is right is app(L, app(L, app(U, app(T, app(T, z)))))
    _, j = opening(T, step(T), z)
    return dict(L=l+1, U=u+1, T=j+1, left_join=l+j+2, right_join=2*(u+1))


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


def check_word(u, v):
    if u is z:
        assert v is z
        return z
    assert u.op == v.op == "app"
    tail = check_word(u.y, v.y)
    return opening(u.x, v.x, tail)[0]


def words(depth):
    letters = (p, L, U, T)
    examples = rounds = 0
    for d in range(depth+1):
        for word in product(letters, repeat=d):
            u = z
            for f in reversed(word):
                u = app(f, u)
            examples += 1
            opts = parallel(u)
            assert len(opts) == 2**(d-word.count(p))
            for nxt in opts:
                v = check_word(u, nxt)
                while v is not z:
                    assert v.op == "app" and v.x in letters
                    v = v.y
                rounds += 1
    return dict(max_length=depth, starts=examples, parallel_edges=rounds)


def packet(tag, x):
    return lam("k", app(tag, app(k, x)))


def lift():
    # Check transport at an arbitrary update and at the self-referential one.
    tags = [I, app(K, I), p]
    for g, tag in product([T, q], tags):
        move = lam("h k", app(h, lam("b", app(k, app(g, b)))))
        term = step(app(move, packet(tag, z)))
        term = at(term, "d", step)
        term = at(term, "dr", step)
        assert term is packet(tag, app(g, z))
    a = at(packet(app(K, I), z), "d", step)
    assert at(a, "d", step) is lam("k", I)
    assert head(app(packet(I, z), p), app(p, z))[1] == 2
    return len(tags)*2


LEAN = r"""import FrontierResearch.Directed.Budget
import FrontierResearch.Factor

namespace Nested
open FrontierResearch T Factor Directed.Budget
local infixl:70 " ∙ " => T.app
variable {A : Type} {letters : T A → Prop} {z : A}
variable {u v w : T A} {i : Nat}

inductive Word (letters : T A → Prop) (z : A) : T A → Prop where
  | last : Word letters z (var z)
  | next {f a} : letters f → Word letters z a → Word letters z (f ∙ a)

structure Completes (letters : T A → Prop) (z : A) : Prop where
  pending : ∀ {f}, letters f → absHead f = false
  finish : ∀ {f g a}, letters f → Par f g → Word letters z a →
    ∃ b, Red (g ∙ a) b ∧ Word letters z b

theorem round (c : Completes letters z) (s : Word letters z u) (d : Par u v) :
    ∃ w, Red v w ∧ Word letters z w := by
  induction s generalizing v with
  | last =>
    cases d
    exact ⟨_, .refl, .last⟩
  | next h _ ih =>
    cases d with
    | root => cases c.pending h
    | app l r =>
      obtain ⟨_,a,b⟩ := ih r
      obtain ⟨_,p,q⟩ := c.finish h l b
      exact ⟨_, (Red.app .refl a).trans p, q⟩

theorem advance (c : Completes letters z) (s : Word letters z u)
    (d : Rounds i u v) : ∃ w, Red v w ∧ Word letters z w := by
  induction i generalizing u v with
  | zero =>
    cases d
    exact ⟨_,.refl,s⟩
  | succ k ih =>
    cases d with
    | more a b =>
      obtain ⟨_,p,q⟩ := round c s a
      obtain ⟨_,x,y⟩ := rectangle b p
      obtain ⟨_,l,r⟩ := ih q x
      exact ⟨_,y.trans l,r⟩

theorem cofinal (c : Completes letters z) (s : Word letters z u) (d : Red u v) :
    ∃ w, Red v w ∧ Word letters z w := by
  obtain ⟨_,h⟩ := count d
  exact advance c s h

#print axioms cofinal
end Nested
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(dict(calls=join(), packet_checks=lift(), checked=words(5)), indent=2))
