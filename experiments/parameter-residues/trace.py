"""Exact de Bruijn traces. No proof search or self-referential trial execution."""
from itertools import product
from pathlib import Path
from collections import Counter
import json
import runpy
import sys

replay = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                            "regular-separation/probe.py"))
app, lam, I, K, old, one, redex, walk, need = (
    replay[k] for k in "app lam I K old one redex walk need".split())
lift = old["lift"]
stats = Counter()
zero = lam(2, 0)
tail = zero


def tup(*terms):
    return (app(0, *(lift(t, 1) for t in terms)),)


def hd(t, steps=None):
    # Every contraction is replayed with independently freshened names.
    n = 0
    while steps is None or n < steps:
        q, path = t, ()
        while isinstance(q, tuple) and len(q) == 2 and not redex(q):
            q, path = q[0], path + (0,)
        if not redex(q):
            break
        t = one(t, path)
        n += 1
        need(n <= 3000, "head budget")
    need(steps is None or n == steps, "unexpected head stop")
    stats["contractions"] += n
    return t


def spine(t):
    rev = []
    while isinstance(t, tuple) and len(t) == 2:
        rev.append(t[1])
        t = t[0]
    return [t, *reversed(rev)]


def child(t, i):
    h, *args = spine(t[0])
    need(h == 0, "tuple head")
    return lift(args[i], -1)


def suc(t):
    return lam(2, app(1, app(lift(t, 2), 1, 0)))


def base(p, q, c, b, t):
    return app(q, p, q, c, b, t)


def stage(p, q, c, b, t, u, v):
    return app(p, p, q, c, b, t, app(c, u), v)


def field(p, q, b, items):
    p, q, b = (lift(v, 1) for v in (p, q, b))
    u = tup(*(lift(x, 1) for x in items))
    return (app(0, b, stage(p, q, 0, b, zero, u, base(p, q, 0, b, zero))),)


def generators(d):
    V = lam(4, field(2, 1, 0, [app(3, 3, 2, 1, 0)]*d))
    W = lam(5, field(3, 2, 1, [app(4, 4, 3, 2, 1, 0)]*d))

    def printed(p, q, b, t):
        return tup(*([app(t, I, I, V, V, p, q, b)]*d))

    p, q, c, b, t, y, v = range(6, -1, -1)
    nxt = app(p, p, q, c, b, suc(t), y, base(p, q, c, b, suc(t)))
    f = lam(7, stage(p, q, c, b, t, printed(p, q, b, t), app(nxt, v)))
    p, q, c, b, t = range(4, -1, -1)
    g = lam(5, app(stage(p, q, c, b, suc(t), printed(p, q, b, t),
                           base(p, q, c, b, suc(t))), base(p, q, c, b, t)))
    for r in (V, W, f, g):
        need(not any(redex(m) for _, m in walk(r)), "normal template")
    return V, W, f, g

def blocks(d):
    V, W, f, g = generators(d)
    u = app(V, V, f, g, 0)
    tag = lam(23, 22)
    x = app(W, W, f, g, 0, tag)
    for r, n in ((u, 4), (x, 5)):
        need(hd(r, n) == field(f, g, 0, [r]*d), "old return")
    # Head c and parameter a are still free. Check the front and back
    # at address zero with U as the raw end and as the old entry.
    c, a = 0, 1
    old_u = tup(*([lift(u, 1)]*d))
    end = base(f, g, c, a, zero)
    fr = hd(stage(f, g, c, a, zero, old_u, end), 7)
    bk = hd(end, 5)
    h = stage(f, g, c, a, suc(zero), old_u, base(f, g, c, a, suc(zero)))
    need(fr[1] == app(h, end), "old tuple not retained")
    need(bk[1] == end and bk[0][1] == h[1], "tail")
    for slot in (fr[0][1][1], bk[0][0][1][1]):
        for i in range(d):
            need(hd(child(slot, i), 3) == lift(u, 1), "decoded print")
    stats["frontBackEntries"] += d * 2
    return f, g


def state_rules():
    P = (tup(1, app(0, 0)),)
    s = tup(1, app(P, P))
    # Distinct free indices 1,0 stand for the two copies of a.
    a, stream = app(0, K), app(0, tail)
    push = (tup(a, tup(a, stream)),)
    pop = (tup(a, app(stream, tail)),)
    read = (app(stream, K),)
    return s, push, pop, read


def stack():
    s, push, pop, read = state_rules()
    for length in range(7):
        for w in product((0, 1), repeat=length):
            tree, count = s, 0
            for x in w:
                tree = app(push if x else pop, tree)
                count = max(0, count + (1 if x else -1))
            need(hd(app(read, tree)) == int(count > 0), "stack probe")
            stats["stackWords"] += 1
    return s, push, pop, read

def old_paths(f, g, rules):
    s, push, pop, read = rules
    R = lam(2, field(f, g, app(read, 0),
                     [app(1, 1, app(h, 0)) for h in (push, pop)]))
    frontier = [(app(R, R, s), 0)]
    for _level in range(4):
        later = []
        for x, count in frontier:
            c, b, stage_term = spine(hd(x, 2)[0])
            need(c == 0 and hd(b) == 1 + int(count > 0), "visible output")
            entries = spine(stage_term)[-2][1]
            for i in (0, 1):
                # Remove the outer c binder after unpacking the tuple.
                v = lift(child(entries, i), -1)
                need(v[0] == app(R, R), "old half")
                later.append((v, max(0, count + (1 if i == 0 else -1))))
            stats["displayedFields"] += 1
        frontier = later


def rotations():
    for k in range(1, 5):
        def proj(i):
            return lam(k, k - 1 - i)
        moves = [app(0, proj((i + 1) % k)) for i in range(k)]
        rotate = (tup(*moves),)
        for bits in product((0, 1), repeat=k):
            state = tup(*bits)
            for i in range(k):
                # Reduce individual tuple entries before the next rotation.
                state = hd(app(rotate, state), 1)
                row = tuple(hd(child(state, j)) for j in range(k))
                need(row == bits[i+1:] + bits[:i+1], "rotor")
                state = tup(*row)
                stats["rotations"] += 1


def main():
    blocks(1)
    old_paths(*blocks(2), stack())
    rotations()
    print(json.dumps(stats, sort_keys=True, indent=2))

LEAN = """namespace ParameterResidues

-- Do conjugate child insertions preserve the entire finite observation?
variable {Route Route' Word : Type}
def readAt (step : Word → Route → Route) (root : Route → Bool) :
    List Word → Route → Bool
  | [], r => root r
  | w :: ws, r => root (step w (List.foldr step r ws))

theorem carry (step : Word → Route → Route) (step' : Word → Route' → Route')
    (h : Route → Route') (comm : ∀ w r, h (step w r) = step' w (h r))
    (l : List Word) (r : Route) :
    h (List.foldr step r l) = List.foldr step' (h r) l := by
  induction l with
  | nil => rfl
  | cons w ws ih => simp only [List.foldr, comm, ih]

theorem observe (step : Word → Route → Route) (step' : Word → Route' → Route')
    (h : Route → Route') (comm : ∀ w r, h (step w r) = step' w (h r))
    (b : Route' → Bool) (l : List Word) (r : Route) :
    readAt step (fun q => b (h q)) l r = readAt step' b l (h r) := by
  cases l with
  | nil => rfl
  | cons w ws =>
    simp only [readAt, comm, carry step step' h comm ws r]

-- Height is a lower bound for deterministic memory with a saturating pop.
def repeatPop {A : Type} (pop : A → A) (q : A) : Nat → A
  | 0 => q
  | n+1 => pop (repeatPop pop q n)

theorem stack {A : Type} (pushed : Nat → A) (pop : A → A) (lit : A → Prop)
    (ok : ∀ n k : Nat, k ≤ n → (lit (repeatPop pop (pushed n) k) ↔ k < n)) :
    ∀ i j : Nat, i < j → pushed i ≠ pushed j := by
  intro i j hij he
  have good := (ok j i (Nat.le_of_lt hij)).2 hij
  rw [← he] at good
  exact (Nat.lt_irrefl i) ((ok i i (Nat.le_refl i)).1 good)

#print axioms carry
#print axioms observe
#print axioms stack
end ParameterResidues
"""

if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        need(not sys.argv[1:], "unknown options")
        main()
