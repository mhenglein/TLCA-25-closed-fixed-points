"""Check finite alignment and the tagged two-slot diagram in a merger control.

The control has a small normal selector in place of the SKI traversal.
No negative printer, depth allowance, or lower bound is simulated.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import json
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
code = runpy.run_path(str(ROOT / "binding-prices/forks.py"))
(app, lam, lift, at, walk, need, I, D, t0, t1, succ, base, stage,
 B, A) = (code[k] for k in
             "app lam lift at walk need I D t0 t1 succ base stage B0 A".split())
gate = code["old"]["gate"]
one, redex, K = (gate[k] for k in ("one", "redex", "K"))
root = (0, 1)
child = (1, 0)
token = (0, 1, 1)
steps = []


def qcode(p, q):
    # Q J I I I gives I and Q J C K I restores the operator.
    # Under j c k i e x a, i has index 3.
    u, v = lift(p, 7), lift(q, 7)
    h = app(3, u, u, v, 0, t0, app(0, 1), app(3, v, u, v, 0, t0))
    body = lam(3, app(0, 2, h))
    return lam(4, app(1, K, I, body, I))


def pending(p, q, t):
    return app(t, I, D, D, qcode(p, q))


def front(p, q, t):
    # t K K is I at zero, K on positive indices.
    return app(t, K, K, K, I, app(t, I, A(p, q), A(p, q), I),
               pending(p, q, t))


def back(p, q, t):
    return B(p, q, pending(p, q, t))


f = lam(6, stage(5, 4, 3, 2, front(5, 4, 2),
                 app(app(5, 5, 4, 3, succ(2), 1, base(5, 4, 3, succ(2))), 0)))
g = lam(4, app(stage(3, 2, 1, succ(0), back(3, 2, 0), base(3, 2, 1, succ(0))),
               base(3, 2, 1, 0)))
Q = qcode(f, g)
P = app(D, D, Q)
S = app(A(f, g), A(f, g), I)
Z = back(f, g, t0)


def layer(x):
    return B(f, g, x)


def T(x):
    st = stage(f, g, 0, t1, lift(x, 1), base(f, g, 0, t1))
    return (app(0, D, stage(f, g, 0, t0, P, app(st, base(f, g, 0, t0)))),)


def step(t, pos):
    # one() compares de Bruijn substitution with an independently named one.
    steps.append(pos)
    return plug(t, pos, one(at(t, pos), ()))


def heads(t, pos, target):
    for _ in range(60):
        u, r = at(t, pos), pos
        if u == target:
            return t
        while not redex(u):
            need(isinstance(u, tuple) and len(u) == 2, ("stopped", len(steps)))
            u, r = u[0], r+(0,)
        t = step(t, r)
    raise AssertionError("long head run")


def open_p(t, pos):
    u = at(t, pos)
    need(u == P, "expected P")
    while len(u) == 2:
        r = pos
        while not redex(u):
            u, r = u[0], r+(0,)
        t = step(t, r)
        u = at(t, pos)
    for r in (pos+root+(0,)*6, pos+root+(1,)+(0,)*4):
        need(at(t, r)[0] == I, "bad guard")
        t = step(t, r)
    need(at(t, pos) == layer(P), "P opening")
    return t


def block(t, pos, is_front):
    h, n = (pos, 6) if is_front else (pos+(1,), 4)
    for i in reversed(range(n)):
        t = step(t, h+(0,)*i)
    for r in (pos+child+(0, 0, 1), pos+child+(1, 1)):
        need(at(t, r) == succ(at(t, pos+(0, 0, 1))), "bad child index")
        t = step(t, r+(0, 0))
    return t


def merge():
    left = heads(S, (), layer(S))
    right = open_p(open_p(P, ()), root+token)
    pos = root+child
    left = block(block(left, root, True), pos, False)
    right = block(block(right, root, True), pos, True)
    left = heads(left, pos+child+token+root+token, P)
    right = heads(right, pos+token, S)
    need(left == right, "merger at index one")
    return len(steps)


def split(t, pos, way):
    if way == "P":
        t = open_p(t, pos)
    t = block(t, pos+root, way == "open")
    return heads(t, pos+root+token, P)


def plug(t, pos, new):
    if not pos:
        return new
    i = pos[0]
    return t[:i]+(plug(t[i], pos[1:], new),)+t[i+1:]


def replay(t, path):
    for p in path:
        t = plug(t, p, one(at(t, p), ()))
    return t


def beta():
    for x in (f, g, Q, D):
        need(all(not redex(u) for _, u in walk(x)), "nonnormal code")
    need([p for p, u in walk(P) if redex(u)] == [(0,)], "extra P redex")
    amount = merge()
    arms = {}
    for way, u, v in (("open", layer(0), T(0)), ("P", P, T(Z)), ("Z", Z, T(Z))):
        j = len(steps)
        need(split(u, (), way) == v, "bad arm "+way)
        arms[way] = steps[j:]
    # Build b by canonical openings first and a final back. On the right,
    # use the open arm and its untouched argument. Test successive early
    # cuts at the literal fields and at the fresh Z without decoding it.
    down = root+child+token
    for k in range(4):
        j = len(steps)
        u = P
        for h in range(k):
            w = down*h
            u = split(open_p(u, w), w, "open")
        u = split(u, down*k, "P")
        b = steps[j:]
        p = [down*(k+1)+r for r in arms["Z"]]
        need(replay(u, p) == T(u), "literal stationary return")
        need(replay(P, b+p) == replay(layer(P), arms["open"]+[down+r for r in b])
             == T(u), "stationary comparison")
        early = u
        for h in range(k+4):
            need(len(early) == 1, "early nonbinder")
            if early == Z:
                early = at(replay(Z, arms["Z"]), down)
            else:
                early = at(early, down)
            if h >= k:
                need(early == Z, "selected raw was changed")
    return dict(merge=amount, arm_steps={k: len(x) for k, x in arms.items()},
                built_steps=len(steps), agreements=list(range(4)))

# The root token carries zero (unmarked) or one positive label.
EMPTY = 0, ()


def grow(t, path, side):
    m, children = t
    if not path:
        if side == "f":
            return 0, ((m, ()),)+children
        need(side == "b", "unknown move")
        return m, children+(EMPTY,)
    j = path[0]-1
    out = grow(children[j], path[1:], side)
    return m, children[:j]+(out,)+children[j+1:]


def addresses(t, path=()):
    yield path, t[0]
    for i, sub in enumerate(t[1], 1):
        yield from addresses(sub, path+(i,))


def marks(t):
    return {m: p for p, m in addresses(t) if m}


def gap(p, q):
    for i in range(max(len(p), len(q))):
        d = (q[i] if i < len(q) else 0)-(p[i] if i < len(p) else 0)
        if d:
            return i, d
    raise AssertionError("repeated mark")


def record(t):
    m = marks(t)
    return tuple(gap(m[i], m[j]) for i, j in combinations(sorted(m), 2))


@cache
def children(t):
    return frozenset(grow(t, p, side) for p, _ in addresses(t)
                     for side in ("b", "f"))


def marked(t, labels, p=()):
    return (labels.get(p, 0), tuple(marked(v, labels, p+(i,))
                                    for i, v in enumerate(t[1], 1)))


def align(trees):
    out = list(trees)
    moves = [[] for _ in trees]

    def add(i, path, side, n):
        need(n >= 0, "negative extension")
        for _ in range(n):
            out[i] = grow(out[i], path, side)
            moves[i].append((path, side))

    def sub(t, path):
        for j in path:
            t = t[1][j-1]
        return t

    def align_at(path):
        nodes = [sub(t, path) for t in out]
        if all(not t[1] for t in nodes):
            need(all(t == nodes[0] for t in nodes), "incompatible leaves")
            return
        vecs = [{m: (p+(0,))[0] for m, p in marks(t).items()} for t in nodes]
        if vecs[0]:
            a = min(vecs[0])
            goal = max(1+v[a]-min(v.values()) for v in vecs)
            goal = max(goal, max(v[a] for v in vecs))
            for i, v in enumerate(vecs):
                add(i, path, "f", goal-v[a])
        arities = [len(sub(t, path)[1]) for t in out]
        for i, n in enumerate(arities):
            add(i, path, "b", max(arities)-n)
        for j in range(1, max(arities)+1):
            align_at(path+(j,))

    align_at(())
    # Replay from the original addresses, updating digits directly. This
    # does not call grow and checks every old and newly introduced node.
    for t, seq in zip(trees, moves):
        d = dict(addresses(t))
        for p, side in seq:
            need(p in d, "unknown node")
            if side == "f":
                k = len(p)
                d = {(q if q[:k] != p else
                      p+((q+(0,))[k]+1,)+q[k+1:]): v for q, v in d.items()}
                d[p] = 0
            else:
                j = 1
                while p+(j,) in d:
                    j += 1
                d[p+(j,)] = 0
        need(d == dict(addresses(out[0])), "different expansions")
    return sum(map(len, moves))


def finite():
    frontier = {EMPTY}
    shapes = set()
    for _ in range(4):
        shapes |= frontier
        frontier = set().union(*(children(t) for t in frontier))
    counts = Counter()
    for r in [1, 2, 3]:
        inputs = [marked(t, dict(zip(ps, range(1, r+1))))
                  for t in shapes for ps in permutations(dict(addresses(t)), r)]
        by_target = {}
        for t in inputs:
            level = {t}
            for _ in range(6-len(dict(addresses(t)))):
                level = set().union(*(children(u) for u in level))
            for y in level:
                need(record(t) == record(y), "gap changed")
            by_target[t] = level
        for a, b in combinations(inputs, 2):
            counts["pairs"] += 1
            match = record(a) == record(b)
            hits = bool(by_target[a] & by_target[b])
            need(not hits or match, "direct matching contradicted record")
            counts["at_six"] += hits
            if match:
                counts["compatible"] += 1
                counts["moves"] += align((a, b))
        for value in set(map(record, inputs)):
            group = [t for t in inputs if record(t) == value]
            counts["simultaneous"] += 1
            align(group)
    for n in range(1, 13):
        u = v = EMPTY
        for j in range(1, n+1):
            u = grow(u, (), "b")
            v = grow(grow(v, (), "b"), (j,), "b")
        a = marked(u, {(j,): j for j in range(1, n+1)})
        b = marked(v, {(j, 1): j for j in range(1, n+1)})
        need(record(a) == record(b), "late shift changed gaps")
        align((a, b))
        counts["late"] += 1
    return dict(counts)

# substitute follows the one-hole argument in RotatingSeeds/Pending.lean.
LEAN = r"""import FrontierResearch

namespace FrontierResearch.RouteOrder
open T

variable {A : Type} {X Y Z P : T A} {B C : T (Option A)}

def put (c : T (Option A)) (x : T A) := sub (plug x) c

def nest (c : T (Option A)) (x : T A) : Nat → T A
| 0 => x
| k+1 => put c (nest c x k)

theorem substitute (x : Red X Y) (c : Red B C) : Red (put B X) (put C Y) := by
  have t : Red (put B X) (put C X) :=
    c.map (fun g => g.subst (fun _ => .refl _))
  refine t.trans ?_
  clear t c
  induction x with
  | refl => exact .refl
  | step p _ ih =>
    refine .step (Par.subst (.refl C) ?_) ih
    intro i
    cases i with
    | none => exact p
    | some => exact .refl _

theorem advance (c : T (Option A)) (z : Red Z (put c Z)) (k : Nat) :
    Red (nest c Z k) (put c (nest c Z k)) := by
  induction k with
  | zero => exact z
  | succ _ ih => exact substitute ih .refl

theorem split (a : Red P (put C P)) (b : Red P (put C Z)) (k : Nat) :
    Red P (nest C Z (k+1)) := by
  induction k with
  | zero => exact b
  | succ _ ih => exact a.trans (substitute ih .refl)

theorem comparison (op : Red B C) (a : Red P (put B P)) (b : Red P (put C Z))
    (z : Red Z (put C Z)) (k : Nat) :
    let U := nest C Z (k+1)
    Red P U ∧ Red U (put C U) ∧ Red P (put C U) ∧ Red (put B P) (put C U) := by
  have p := split (a.trans (substitute .refl op)) b k
  have q := advance C z (k+1)
  exact ⟨p, q, p.trans q, substitute p op⟩

theorem offsets {ι : Type} (a b : ι → Int) (j : ι)
    (h : ∀ i, a i - a j = b i - b j) :
    ∃ l r : Int, 0 ≤ l ∧ 0 ≤ r ∧ ∀ i, a i + l = b i + r := by
  by_cases p : b j ≤ a j
  · refine ⟨0, a j - b j, by omega, by omega, fun i => ?_⟩
    specialize h i
    omega
  · refine ⟨b j - a j, 0, by omega, by omega, fun i => ?_⟩
    specialize h i
    omega

#print axioms advance
#print axioms split
#print axioms comparison
#print axioms offsets
end FrontierResearch.RouteOrder"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif not sys.argv[1:]:
        print(json.dumps({"beta": beta(), "trees": finite()}, sort_keys=True))
    else:
        raise SystemExit("use no arguments or --stdin")
