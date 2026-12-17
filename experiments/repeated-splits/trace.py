"""Check the literal programs and residuals at a reader. Python 3.12."""
from collections import Counter
from itertools import count
import json
from pathlib import Path
import runpy
import sys

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print("""import FrontierResearch
namespace FrontierResearch.Test
open T
set_option autoImplicit false
variable {A B : Type} {p q : Bool} {x y z m n : T A}

def Allowed (p : Bool) (x m : T A) : Prop :=
  ∀ s : A → Closed, Beta (sub s x) ident → Beta (sub s m) ident → p = true

theorem Allowed.rn (h : Allowed p x m) (f : A → B) :
    Allowed p (ren f x) (ren f m) := by
  intro s a b
  rw [subRen] at a b
  exact h _ a b

theorem Allowed.inst (h : Allowed p x m) (f : A → T B) :
    Allowed p (sub f x) (sub f m) := by
  intro s a b
  rw [subSub] at a b
  exact h _ a b

theorem Allowed.move (h : Allowed p x m) (a : Par x y) (b : Par m n) :
    Allowed p y n := by
  intro s c d
  exact h s (((a.subst (fun t => Par.refl (s t))).sound).trans c)
    (((b.subst (fun t => Par.refl (s t))).sound).trans d)

inductive Round (p : Bool) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Round p (var x) (var x)
  | app {A : Type} {a b c d : T A} :
      Round p a c → Round p b d → Round p (app a b) (app c d)
  | lam {A : Type} {a b : T (Option A)} : Round p a b → Round p (lam a) (lam b)
  | root {A : Type} {a b : T (Option A)} {c d : T A} :
      Allowed p (lam a) c → Round p a b → Round p c d →
      Round p (app (lam a) c) (sub (plug d) b)

theorem Round.forget (h : Round p x y) : Par x y := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l
  | root _ _ _ l r => exact .root l r

theorem Round.rn (h : Round p x y) (f : A → B) :
    Round p (ren f x) (ren f y) := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ l => exact .lam (l _)
  | root a _ _ l r =>
    rw [contractRen]
    exact .root (a.rn f) (l _) (r _)

theorem liftRound {s t : A → T B} (h : ∀ u, Round p (s u) (t u)) :
    ∀ u, Round p (up s u) (up t u)
  | none => .var _
  | some u => (h u).rn some

theorem Round.inst (h : Round p x y) {s t : A → T B}
    (f : ∀ u, Round p (s u) (t u)) : Round p (sub s x) (sub t y) := by
  induction h generalizing B with
  | var => exact f _
  | app _ _ l r => exact .app (l f) (r f)
  | lam _ l => exact .lam (l (liftRound f))
  | root a _ _ l r =>
    rw [contractSub]
    exact .root (a.inst s) (l (liftRound f)) (r f)

theorem Round.fire {a b : T (Option A)} (h : Round p a b) (k : Round p m n) :
    Round p (sub (plug m) a) (sub (plug n) b) := by
  apply h.inst
  intro u
  cases u with
  | none => exact k
  | some => exact .var _

theorem swap (h : Round p x y) (k : Round q x z) :
    ∃ w, Round q y w ∧ Round p z w := by
  induction h with
  | var => cases k; exact ⟨_, .var _, .var _⟩
  | lam _ i =>
    cases k with
    | lam a =>
      obtain ⟨_,l,r⟩ := i a
      exact ⟨_,.lam l,.lam r⟩
  | app a b i j =>
    cases k with
    | app c d =>
      obtain ⟨_,l,r⟩ := i c
      obtain ⟨_,u,v⟩ := j d
      exact ⟨_,.app l u,.app r v⟩
    | root e c d =>
      have guard := e.move a.forget b.forget
      cases a
      obtain ⟨_,l,r⟩ := i (.lam c)
      obtain ⟨_,u,v⟩ := j d
      cases l with
      | lam l =>
        cases r with
        | lam r => exact ⟨_,.root guard l u,r.fire v⟩
  | root e a b i j =>
    cases k with
    | app c d =>
      have guard := e.move c.forget d.forget
      cases c with
      | lam c =>
        obtain ⟨_,l,r⟩ := i c
        obtain ⟨_,u,v⟩ := j d
        exact ⟨_,l.fire u,.root guard r v⟩
    | root _ c d =>
      obtain ⟨_,l,r⟩ := i c
      obtain ⟨_,u,v⟩ := j d
      exact ⟨_,l.fire u,r.fire v⟩

#check swap
#print axioms swap
end FrontierResearch.Test""")
    raise SystemExit

base = Path(__file__).resolve().parents[2]
stream = runpy.run_path(str(base / "experiments/serial-projection/trace.py"))
probe = stream["pr"]["old"]["probe"]
(app, lam, redex, one, K, I, omega, need, walk) = (
    probe[k] for k in ("app", "lam", "redex", "one", "K", "I", "omega", "need", "walk"))
(half, T, data, label, plain, head, at, append, over, replay, second) = (
    stream[k] for k in ("half", "T", "data", "label", "plain", "head", "at",
                        "append", "over", "replay", "second"))
E = lam(2, 0)
L = lam(1, app(0, E))
small = lam(1, app(0, 0))
totals = Counter()


def numeral(k):
    t = 0
    for _ in range(k+1):
        t = app(1, t)
    return lam(2, t)


# Build syntax using named variables, then independently check individual
# beta steps with named substitution and de Bruijn substitution.
def absn(names, t):
    for a in reversed(names):
        t = (a, t, None)
    return t


def index(t, env=""):
    if isinstance(t, str):
        return env.index(t)
    if isinstance(t, int):
        return t  # only inside a previously built closed combinator
    if len(t) == 3:
        return (index(t[1], t[0]+env),)
    return tuple(index(c, env) for c in t)


def pair(a, b):
    return absn("p", app("p", a, b))


def succ(t):
    return absn("qx", app(t, absn("ub", app("q", app("u", K))),
                          absn("b", app("q", "x")), K))


def mk(b, t, w, a, m=None, tail=None):
    return app(b[m is None], *b, t, w, a, *((m, tail) if m is not None else ()))


def point(b, t):
    h, k, f, g, y = b
    return app(y, y, t, h, k, half, small, f, g)


def front(b, t, w):
    h, k, f, g, y = b
    c = absn("up", app("p", y, I, y, "u", h, k, half, small, f, g))
    return app(t, L, w, K, I, c, t, K)


def installed(b, w, x, a="a"):
    t = numeral(0)
    return absn(a, mk(b, t, w, a, app(a, x), mk(b, t, w, a)))


def blocks(b, t, w, a, m, v):
    s = succ(t)
    z = mk(b, s, w, a)
    if len(b) == 5:
        new = front(b, t, w)
        back = app(t, lam(1, small), small, small)
    else:
        new = back = pair(w, installed(b, w, point((h0, k0, *b), t), "j"))
    return (mk(b, t, w, a, app(a, new), app(mk(b, s, w, a, m, z), v)),
            app(mk(b, s, w, a, app(a, back), z), mk(b, t, w, a)))


def generators(b):
    left, right = blocks(b, "t", "w", "a", "m", "v")
    return index(absn(b+"twamv", left)), index(absn(b+"twa", right))


h0, k0 = generators("hkfgy")
f0, g0 = generators("fgy")
r = app(*"yythklufg")
c = installed("hkfgy", app("l", "l", T), app("u", "u"))
Y = index(absn("ythklufg", pair(installed("hkfgy", app("l", "l", T), r),
                               installed("fgy", c, r))))
G = (h0, k0, f0, g0, Y)
J = G[2:]


def at_head(t, n):
    for _ in range(n):
        p, u = (), t
        while not redex(u):
            need(isinstance(u, tuple) and len(u) == 2, "premature stop")
            p, u = p+(0,), u[0]
        t = one(t, p)
        totals["named_replays"] += 1
    return t


def syntax():
    for t in G:
        need(not any(redex(x) for _, x in walk(t)), "generator not normal")
    for k in range(6):
        t = numeral(k)
        s = index(succ(t))
        while p := next((p for p, x in walk(s) if redex(x)), None):
            s = one(s, p)
            totals["named_replays"] += 1
        need(s == numeral(k+1), "successor")

    for t in (numeral(0), omega):
        p = point(G, t)
        B = installed(G, data(0), omega)
        out = index(pair(installed(G, data(0), p), installed(J, B, p)))
        need(at_head(p, 8) == out, "pair installation")
        totals["openings"] += 1

    for b in (G, J):
        for k in (0, 2):
            t, w, a = numeral(k), data(1), 0
            m, v = app(a, K), omega
            # Free letter a at the block, all other operands closed.
            z = mk(b, t, w, a)
            inputs = mk(b, t, w, a, m, v), z
            for src, dst, extra in zip(inputs, blocks(b, t, w, a, m, v), (5, 3)):
                need(at_head(src, len(b)+extra) == index(dst), "generator block")
                totals["blocks"] += 1

    for k in range(5):
        t = numeral(k)
        call = index(front(G, t, data(k+2)))
        # t L stream -> second^(k+1). Each tail selection takes four steps.
        goal = point(G, t)
        need(at_head(call, 2+4*(k+1)+3+2+4) == goal, "literal front")
        totals["fronts"] += 1


def reader(k, i):
    # Project j turns over a first read of cell k+1, including the
    # flattening of its successor chain. The final C, N, K are omitted.
    t = label(app(numeral(k), L, data(i), K, I), count())
    j = max(0, k+1-i)
    turns, early = [], []
    u = t
    for n in range(i, i+j):
        p = (0, 0, 1) + second*n
        for _ in range(2):
            u = append(u, turns, head(u, p))
        for _ in range(2):
            u = append(u, turns, head(u, p+second+(1, 0)))
    raw = t
    for _ in range(2+4*(k+1)+2*(k+2-i)+3):
        raw = append(raw, early, head(raw))
    # sigma^j(T) applied to I. Only perform inner function applications,
    # leaving the identity sequence untouched until after the projection.
    for _ in range(j):
        raw = append(raw, early, head(raw, (0, 0)))
    raw = append(raw, early, head(raw))
    need(plain(raw) == app(I, *([I]*j)), "early spine")
    projected = over(t, turns, early)
    locs = list(filter(bool, projected))
    need(len(locs) == j, "projected groups")
    for n, group in enumerate(locs):
        p, = group
        need(p == (0,)*(j-1-n) and plain(at(raw, p)) == app(I, I),
             "wrong contraction")
        raw = replay(raw, [group])
        totals["projected_identities"] += 1
    need(plain(raw) == I, "projected endpoint")
    totals["readers"] += 1


if __name__ == "__main__":
    syntax()
    for k in range(6):
        for i in sorted({0, k//2, k+1}):
            reader(k, i)
    totals["labelled_squares"] = stream["pr"]["stats"]["squares"]
    print(json.dumps(totals, sort_keys=True))
