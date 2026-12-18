"""Finite replay and focused Lean input for notes/repeated-assignments.md."""
from itertools import product
import json
from pathlib import Path
import runpy
import sys


core = runpy.run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent/control.py"))
app, lam, subst, named, check = (core[k] for k in ("app", "lam", "subst", "named_step", "check"))
I, K, tag = (core[k] for k in ("I", "K", "tag"))


def indexed(t, env=()):
    if isinstance(t, str):
        return env.index(t)
    if isinstance(t, int):
        return t
    if len(t) == 3:
        name, body, _ = t
        return (indexed(body, (name,)+env),)
    return tuple(indexed(u, env) for u in t)


def bind(names, t):
    for name in reversed(names):
        t = (name, t, None)
    return t


def fire(t, path):
    if not path:
        (body,), value = t
        return subst(body, value)
    i = path[0]
    return t[:i]+(fire(t[i], path[1:]),)+t[i+1:]


def head(t):
    pos = ()
    while len(t) == 2 and len(t[0]) == 2:
        pos += (0,)
        t = t[0]
    check(len(t) == 2 and len(t[0]) == 1)
    return pos


def contract(t, path):
    r = fire(t, path)
    check(r == named(t, path))
    return r


def dispatch():
    # Two reserved addresses. The small selector uses the second branch
    # for all positive indices. Only addresses 0 and 1 are tested.
    zero = lam(2, 0)
    one = lam(2, app(1, app(zero, 1, 0)))
    p, q, a, t, y, v = "pqatyv"

    def A(i):
        return lam(2, app(1, (zero, lam(2, app(1, 0)))[i]))

    def B(x):
        return bind("lr", app("r", x))

    def box(x):
        return bind("s", app("s", x))

    def tail(j):
        return app(q, p, q, a, j)

    def stage(j, x):
        return app(p, p, q, a, j, app(a, x), tail(j))

    def select(j):
        return app(j, lam(1, zero), K)

    def branch(i):
        return bind("u", B(box(bind("a", stage(zero, A(i))))))

    def second(j):
        return app(select(j), branch(0), branch(1), j)

    inc = bind("uw", app("u", app(t, "u", "w")))
    end = app(select(t), A(0), A(1))
    f = bind("pqatyv", app(p, p, q, a, t, app(a, end),
             app(p, p, q, a, inc, y, tail(inc), v)))
    g = bind("pqat", app(stage(inc, second(t)), tail(t)))
    p, q = f, g

    lengths = []
    for i, j in enumerate((zero, one)):
        original = indexed(second(j))
        n = 0
        while len(original) == 2:
            check(original[1] == j and n < 20)
            original = contract(original, head(original))
            n += 1
        expected = indexed(B(box(bind("a", stage(zero, A(i))))))
        check(original == expected)
        lengths.append(n)
        check(contract(contract(app(K, expected, I), (0,)), ()) == expected)

    # Two head steps to a literal box at a state with H = I.
    h = I
    r = indexed(bind("vt", box(bind("a", stage(zero, B(app(v, v, app(h, t))))))))
    for j in range(3):
        arg = tag(j)
        state = app(r, r, arg)
        target = indexed(box(bind("a", stage(zero, B(app(r, r, app(h, arg)))))))
        check(contract(contract(state, (0,)), ()) == target)
    return dict(dispatch_lengths=lengths, state_checks=3)

# Indices 0,1 are reserved. The three active instructions may have
# offset 0 or 1 or halt at an anchor, or stay undefined.
anchors = [(-1, 0), (-2, 0)]
names = anchors + list(product(range(5), range(6)))
domain = [i for i in names if i[1] < 5]


def up(i, n=1):
    return i if i[0] < 0 else (i[0], i[1]+n)


def redirects(events):
    seen = {}
    emitted = []
    count = 0
    for v, target in events.items():
        x, weight = target
        visited = set()
        while x in seen and x not in visited:
            visited.add(x)
            x, h = seen[x]
            weight += h
        divert = x == v and weight > 0
        emitted.append(((v, 0), anchors[0] if divert else target))
        count += divert
        seen[v] = target
    return emitted, count


def trial(events, column, targets):
    # Finite congruence closure using symbols A(i) and C(A(i)).
    # This does not decide equality in the lambda calculus.
    a = {i: k for k, i in enumerate(names)}
    c = {i: k+len(a) for k, i in enumerate(domain)}
    edges = [(a[up(i)], c[i]) for i in domain]
    edges.extend((a[u], a[v]) for u, v in column)
    edges.extend((a[(k, 1)], c[t]) for k, t in enumerate(targets))
    n = len(a)+len(c)
    group = list(range(n))

    def union(i, j):
        x, y = group[i], group[j]
        if x == y:
            return False
        for m, r in enumerate(group):
            if r == y:
                group[m] = x
        return True

    for i, j in edges:
        union(i, j)
    changed = True
    while changed:
        changed = False
        source = {}
        for i, node in c.items():
            if union(node, source.setdefault(group[a[i]], node)):
                changed = True
    for v, t in events.items():
        for h in range(2):
            check(group[a[(v, h)]] == group[a[up(t, h)]])
    bases = [group[a[(k, 0)]] for k in range(2)]
    check(bases[0] != bases[1] and set(bases).isdisjoint(group[j] for j in c.values()))

    # Rebuild the actual multigraph with the C vertices merged only
    # according to the computed equivalence of their A arguments.
    aliases = {c[i]: n+group[a[i]] for i in c}
    graph = {}
    for i, j in edges:
        j = aliases.get(j, j)
        graph.setdefault(i, []).append(j)
        graph.setdefault(j, []).append(i)
    for anchor in anchors:
        # Check treeness by counting, without using the orientation.
        reached = set()
        todo = [a[anchor]]
        while todo:
            node = todo.pop()
            if node not in reached:
                reached.add(node)
                todo.extend(graph[node])
        check(sum(len(graph[x]) for x in reached) == 2*(len(reached)-1))


def graphs():
    keys = [2, 3, 4]
    choices = [None, *anchors, *product(range(5), range(2))]
    tables = diverts = 0
    targets = [anchors, [(1, 0), (0, 0)], [(2, 1), (2, 1)]]
    for row in product(choices, repeat=len(keys)):
        events = {v: z for v, z in zip(keys, row) if z is not None}
        column, num = redirects(events)
        diverts += num
        for t in targets:
            trial(events, column, t)
        tables += 1
    return dict(tables=tables, redirections=diverts, graphs=len(targets)*tables)


LEAN = r"""import Std
namespace Assigned
variable {V : Type} {out : V → Option (Nat × V)}

inductive Route (out : V → Option (Nat × V)) : Option Nat → V → V → List Nat → Prop where
  | nil (p : Option Nat) (x : V) : Route out p x x []
  | step {p : Option Nat} {i x y z l} (ne : p ≠ some i)
    (edge : out x = some (i,y) ∨ out y = some (i,x))
    (tail : Route out (some i) y z l) : Route out p x z (i :: l)

def Block (out : V → Option (Nat × V)) (p : Option Nat) (x : V) : Prop :=
  ∀ i y, out x = some (i,y) → p = some i

variable {p : Option Nat} {x y z r s : V} {i j : Nat} {l : List Nat}
theorem sinkBlock (h : out x = none) (p) : Block out p x := by
  intro i y e
  rw [h] at e
  contradiction

theorem turn (h : out x = some (i,y)) : Block out (some i) x := by
  intro k z e
  rw [h] at e
  cases e
  rfl

theorem sinkEnd (a : Route out p x y l) (b : Block out p x) (e : out y = none) :
    x = y ∧ l = [] := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | step ne edge _ ih =>
    rcases edge with q|q
    · exact False.elim (ne (b _ _ q))
    · obtain ⟨rfl,_⟩ := ih (turn q) e
      rw [e] at q
      contradiction

theorem oneEnd (a : Route out p x y l) (b : Block out p x)
    (e : out y = some (j,s)) (es : out s = none) :
    (x = y ∧ l = []) ∨ (x = s ∧ l = [j]) := by
  induction a with
  | nil => exact .inl ⟨rfl,rfl⟩
  | step ne edge _ ih =>
    rcases edge with q|q
    · exact False.elim (ne (b _ _ q))
    rcases ih (turn q) e with ⟨rfl,rfl⟩|⟨rfl,_⟩
    · rw [e] at q
      cases q
      exact .inr ⟨rfl,rfl⟩
    · rw [es] at q
      contradiction

theorem twoEnds (a : Route out p x y l) (dif : x ≠ y)
    (u : out x = some (i,r)) (v : out y = some (j,s))
    (ur : out r = none) (vs : out s = none) :
    r = s ∧ l = [i,j] := by
  cases a with
  | nil => contradiction
  | step ne edge path =>
    rcases edge with q|q
    · rw [u] at q
      cases q
      rcases oneEnd path (sinkBlock ur _) v vs with ⟨rfl,_⟩|⟨rfl,rfl⟩
      · rw [ur] at v
        contradiction
      · exact ⟨rfl,rfl⟩
    · rcases oneEnd path (turn q) v vs with ⟨rfl,_⟩|⟨rfl,_⟩
      · rw [v] at q
        cases q
        rw [vs] at u
        contradiction
      · rw [vs] at q
        contradiction

#print axioms sinkEnd
#print axioms oneEnd
#print axioms twoEnds
end Assigned"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif not sys.argv[1:]:
        print(json.dumps(dict(**dispatch(), **graphs()), sort_keys=True))
    else:
        raise SystemExit("usage: replay.py [--stdin]")
