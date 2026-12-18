"""Residual supplies and changes of arguments in ordinary de Bruijn syntax."""
from collections import Counter
import json
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parents[1]
p = runpy.run_path(str(root / "regular-separation/probe.py"))
app, walk, I, K, lam, one, redex, need, delayed, omega = (
    p[k] for k in "app walk I K lam one redex need delayed omega".split())
lift = p["old"]["lift"]
E = (I,)
stats = Counter()


def fire(t, path):
    stats["beta"] += 1
    return one(t, path)


def nf(t):
    for _ in range(200):
        path = next((a for a, v in walk(t) if redex(v)), None)
        if path is None:
            return t
        t = fire(t, path)
    raise AssertionError("unexpected budget exhaustion")


def head_step(t):
    pos = ()
    head = t
    while not redex(head):
        need(isinstance(head, tuple) and len(head) == 2, "no head contraction")
        pos += (0,)
        head = head[0]
    return fire(t, pos)


def split(t):
    args = []
    while isinstance(t, tuple) and len(t) == 2:
        t, u = t
        args.append(u)
    return t, args[::-1]


def short_run(t, q=(1, 1), depth=0, supplied=0):
    """Return occurrence count, longest run and the trailing run here."""
    if isinstance(t, int):
        a = t-depth
        return int(0 <= a < len(q) and supplied < q[a]), 0, 0
    if len(t) == 1:
        count, best, _ = short_run(t[0], q, depth+1)
        return count, best, 0
    x, l, tail = short_run(t[0], q, depth, supplied+1)
    y, r, _ = short_run(t[1], q, depth)
    now = tail+1 if y else 0
    return x+y, max(l, r, now), now


def packet_builder(m):
    # B(u,v,x,y) = λc.c (u (v x)) (v (u y)).
    # T1 swaps u,v. T2 preserves them.
    r = 2*m-1
    n = 2*r
    a, b = n+2, n+2-r
    body = lam(n+3, app(0, app(a, app(b, 2)), app(b, app(a, 1))))
    code = (delayed(body),)
    states = list(range(n, 0, -1))

    def expression(index):
        proj = (delayed(lam(n, n-1-index)),)
        return app(0, E, proj, I, *states)

    def child(i, j):
        args = [expression(i)]*r + [expression(j)]*r
        return app(0, I, n+1, *args, 0)

    D = lam(n+2, app(0, E, code, I, *states, child(r, 0), child(0, r)))
    U = (app(0, D),)
    need(not any(redex(z) for _, z in walk(U)), "non-normal selector")

    def packet(t, s):
        return app(U, I, t, *([s[0]]*r + [s[1]]*r), U)
    return n, packet


def stops(packet, n, t, states):
    obj = packet(t, states)
    out = []
    for arity in [n+3, n+3, *range(n+2, 0, -1)]:
        _, args = split(obj)
        need(len(args) == arity, "pending arity")
        out.append(obj)
        obj = head_step(obj)
    return out, obj


def check_opening(m):
    n, packet = packet_builder(m)
    result = []
    for t in (I, K, omega):
        src, opened = stops(packet, n, t, (0, 1))
        for obj in src:
            need(short_run(obj, (1, 0))[1] >= m, "lost run")
        # Hold the pending calls opaque while decoding the surrounding B.
        top, args = split(opened)
        context = nf(app(top, *args[:-2], 2, 3))
        need(context == (app(0, app(1, app(2, 3)), app(2, app(1, 4))),),
             "not the required B")
        need(short_run(context)[0] == 0, "unapplied parameter in B")
        for i, expected in enumerate([(1, 0), (0, 1)]):
            inner = args[-2+i]
            h, parts = split(inner)
            actual = app(h, *parts[:2], *(nf(z) for z in parts[2:-1]), parts[-1])
            need(actual == packet(t, expected), "state projection")
        result.append([short_run(o, (1, 0))[1] for o in src])
    one_tag, _ = stops(packet, n, I, (0, 1))
    other_tag, _ = stops(packet, n, K, (0, 1))
    need(not set(one_tag).intersection(other_tag), "tag collision")
    items = set(one_tag + other_tag)
    for o in items:
        def below(t, depth):
            if isinstance(t, tuple):
                for u in t:
                    d = depth+(len(t) == 1)
                    if redex(u) or (isinstance(u, tuple) and len(u) == 2):
                        yield u, d
                    yield from below(u, d)
        lifted = {0: items}
        for u, d in below(o, 0):
            if d not in lifted:
                lifted[d] = {lift(v, d) for v in items}
            need(u not in lifted[d], "nested whole packet")
    return result[0]


def nesting():
    # A real opposite call in a state, including copies under pending binders.
    n, packet = packet_builder(1)
    inner = packet(K, (0, 1))
    dirty = app(K, 0, inner)
    before, _ = stops(packet, n, I, (dirty, 1))
    after, _ = stops(packet, n, I, (0, 1))
    counts = []

    def find(t, pos=(), depth=0):
        if isinstance(t, int):
            return
        if len(t) == 2 and t[0] == app(K, depth) and t[1] == lift(inner, depth):
            yield pos
        else:
            for i, u in enumerate(t):
                yield from find(u, pos+(i,), depth+(len(t) == 1))

    for x, y in zip(before, after):
        ps = list(find(x))
        need(ps, "nested call missing")
        counts.append(len(ps))
        for a in ps:
            x = fire(x, a+(0,))
            x = fire(x, a)
        need(x == y, "maximal state normalization")
    return counts

def rewrites(t, depth=0, whole=None, path=()):
    # Free variables 0,1,2 denote elements of the additive group modulo 3.
    if whole is None:
        whole = t

    def replace(u, q, v):
        if not q:
            return v
        i = q[0]
        return u[:i]+(replace(u[i], q[1:], v),)+u[i+1:]

    if isinstance(t, int):
        return
    if redex(t):
        yield fire(whole, path)
    if len(t) == 2 and isinstance(t[0], int) and depth <= t[0] < depth+3:
        g, y = t[0]-depth, t[1]
        if not g:
            stats["unit"] += 1
            yield replace(whole, path, y)
        if (isinstance(y, tuple) and len(y) == 2 and
                isinstance(y[0], int) and depth <= y[0] < depth+3):
            stats["product"] += 1
            h = y[0]-depth
            yield replace(whole, path, app(depth+(g+h) % 3, y[1]))
    for i, u in enumerate(t):
        yield from rewrites(u, depth+(len(t) == 1), whole, path+(i,))


def action_nf(t):
    todo, seen, ends = [t], set(), set()
    while todo:
        u = todo.pop()
        if u in seen:
            continue
        seen.add(u)
        need(len(seen) <= 1000, "action graph")
        nxt = list(rewrites(u))
        stats["branching"] += len(nxt) >= 2
        if not nxt:
            ends.add(u)
        todo.extend(nxt)
    need(len(ends) == 1, "action fork")
    stats["graphs"] += 1
    return ends.pop()


def control():
    for i in range(3):
        need(action_nf(i) == i, "bare symbol")
        for j in range(3):
            for k in range(3):
                t = app(i, app(j, app(k, app(I, 3))))
                a = (i+j+k) % 3
                need(action_nf(t) == (app(a, 3) if a else 3), "associativity")
            twin = (app(0, 0),)
            z = app(i, app(j, 3))
            need(action_nf(app(twin, z)) == action_nf(app(z, z)), "duplication")
            need(action_nf(app(K, 3, z)) == 3, "erasure")
    tree = (app(0, app(2, app(3, 4)), app(3, app(2, 5))),)
    need(action_nf(tree) == (app(0, 4, 5),), "inverse pair under binder")
    need(nf(tree) == tree, "ordinary beta changed the formal pair")

    # Applied heads can be expanded and supplied by beta. Bare ones cannot.
    ex = (app(1, 0),)
    ey = (app(2, 0),)
    rhs = app(ex, app(ey, 2))
    need(nf(rhs) == app(0, app(1, 2)), "applied")
    need(nf(ex) != 0, "accidental eta")
    d = 0
    spine = []
    for _ in range(9):
        n, longest, _ = short_run(d)
        need(n == 1 and longest < 2, "divergent state")
        spine.append(longest)
        d = app(omega, d)
        need(fire(d, (0,)) == d, "omega")
    # Countertest H y a = a (F (y I)). The successor no longer carries a.
    need(short_run(0)[0] == 1 and short_run(I)[0] == 0, "forgotten argument")
    return spine


LEAN = r"""import FrontierResearch
open FrontierResearch FrontierResearch.T
namespace SupplyTest
variable {A B : Type}

def liftQ (f : A → Nat) : Option A → Nat
  | none => 0
  | some a => f a

def Good {A : Type} (f : A → Nat) (k : Nat) : T A → Prop
  | var x => f x ≤ k
  | app l r => Good f (k+1) l ∧ Good f 0 r
  | lam b => Good (liftQ f) 0 b

theorem more {f : A → Nat} {k l : Nat} (t : T A)
    (h : k ≤ l) (p : Good f k t) : Good f l t := by
  induction t generalizing k l with
  | var x => exact Nat.le_trans p h
  | app u v a _ =>
    rw [Good] at p ⊢
    exact ⟨a (Nat.succ_le_succ h) p.1, p.2⟩
  | lam => exact p

theorem rename {f : A → Nat} {g : B → Nat} {r : A → B} {k : Nat}
    (t : T A) (e : ∀ x, g (r x) = f x) (p : Good f k t) :
    Good g k (ren r t) := by
  induction t generalizing B k with
  | var x => rw [ren,Good,e]; exact p
  | app u v a b =>
    rw [Good] at p
    rw [ren, Good]
    exact ⟨a e p.1, b e p.2⟩
  | lam u a =>
    rw [ren, Good]
    apply a _ p
    intro x
    cases x with
    | none => rfl
    | some v => exact e v

theorem supply {f : A → Nat} {g : B → Nat} {s : A → T B} {k : Nat}
    (t : T A) (e : ∀ x j, f x ≤ j → Good g j (s x)) (p : Good f k t) :
    Good g k (sub s t) := by
  induction t generalizing B k with
  | var x => exact e x _ p
  | app u v a b =>
    rw [Good] at p
    rw [sub, Good]
    exact ⟨a e p.1, b e p.2⟩
  | lam u a =>
    rw [sub, Good]
    rw [Good] at p
    apply a _ p
    intro x j h
    cases x with
    | none => exact h
    | some v =>
      rw [up]
      exact rename _ (fun _ => rfl) (e v j h)

theorem parGood {f : A → Nat} {k : Nat} {t u : T A}
    (d : Par t u) (p : Good f k t) : Good f k u := by
  induction d generalizing k with
  | var => exact p
  | app _ _ a b =>
    rw [Good] at p ⊢
    exact ⟨a p.1,b p.2⟩
  | lam _ a => exact a p
  | @root A t t' u u' _ _ a b =>
    rw [Good, Good] at p
    apply more _ (Nat.zero_le k)
    apply supply _ _ (a p.1)
    intro x j h
    cases x with
    | none => exact more _ h (b p.2)
    | some => exact h

theorem redGood {f : A → Nat} {k : Nat} {t u : T A}
    (d : Red t u) (p : Good f k t) : Good f k u := by
  induction d with
  | refl => exact p
  | step d _ ih => exact ih (parGood d p)

#print axioms redGood
end SupplyTest

-- Distant inputs L, intermediate inputs N, results R.
theorem cutLevel {L N R : Type}
    (P : N → N → R) (C : L → N) (out : N → R)
    (W A : N) (w a : L) (root : R)
    (cw : C w = W) (ca : C a = A)
    (axes : ∀ x, P x A = out x)
    (left : ∀ x, P (C x) W = root)
    (right : ∀ y, P W (C y) = root)
    (perp : (∀ x, P (C x) (C w) = root) →
        (∀ y, P (C w) (C y) = root) → ∀ x y, P (C x) (C y) = root) :
    ∀ x, out (C x) = root := by
  have all := perp
      (by intro x; rw [cw]; exact left x)
      (by intro y; rw [cw]; exact right y)
  intro x
  rw [← axes, ← ca]
  exact all x a

#print axioms cutLevel"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        need(len(sys.argv) == 1, "arguments")
        outcome = dict(runs=[check_opening(m) for m in (1, 2)],
                       hidden_copies=nesting(), omega_runs=control())
        print(json.dumps(outcome, sort_keys=True))
        print(json.dumps(stats, sort_keys=True))
