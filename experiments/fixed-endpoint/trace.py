"""Graph, potential and exact de Bruijn controls for the fixed endpoint."""
from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path
import runpy
import sys

counts = Counter()


def need(ok, what):
    if not ok:
        raise AssertionError(what)


def fee(i):
    return (i+2)**2


def ancestors(d):
    out = [set() for _ in d]
    for v in range(len(d)):
        x = v
        while x >= 0:
            if v in out[x]:
                return None
            out[x].add(v)
            x = d[x]
    return out


def potential(d, an):
    for c in (1, 3, 4, 7, 11, 23, 47, 83):
        w = [c + sum(max(0, c+1-fee(t)) for t in a) for a in an]
        for value in w:
            need(c <= value < fee(c), "new certificate")
            counts["fresh"] += 1
        for u, v in enumerate(d):
            if v >= 0:
                need(w[u]+c < w[v]+fee(v), "old certificate")
                counts["old"] += 1
                counts["needs_extra"] += int(fee(v) <= c)


def kernel(d):
    # Two spellings per ordinary input. -1 stands for the anchor, -2
    # stands for an outsider. All periodic phases are in the anchor class.
    n = len(d)
    graph = defaultdict(set)

    def link(a, b):
        graph[a].add(b)
        graph[b].add(a)

    def name(i):
        return (2, 0) if i == -1 else (1, i, 0)

    link(name(-1), (0, -1))
    for i, v in enumerate(d):
        link(name(i), (1, i, 1))
        if v >= 0:
            link((1, v, 1), (0, i))
    table = {}
    for a, b in product(range(-1, n), repeat=2):
        if (a+b) % 4:
            table[a, b] = z = (2*a+b) % (n+1)-1
            link(name(z), (3, a, b))
    link((4, 0), (4, 0))

    def component(start):
        seen = set()
        stack = [start]
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                stack.extend(graph[v])
        return seen

    names = {name(i) for i in range(-1, n)}
    for i in range(-1, n):
        need(names & component(name(i)) == {name(i)}, "name collision")
    for a in range(-2, n):
        actual = component((0, a))
        expected = set()
        if a == -1:
            expected = {name(-1)}
        elif a >= 0 and d[a] >= 0:
            expected = {name(d[a])}
        need(actual & names == expected, "predecessors")
        for b in range(-2, n):
            merged = a == b or a >= 0 and b >= 0 and d[a] == d[b] >= 0
            need(((0, b) in actual) == merged, "input kernel")
            counts["input_pairs"] += 1
            output = {name(table[a, b])} if (a, b) in table else set()
            need(component((3, a, b)) & names == output, "table domain")
            counts["table_calls"] += 1


def graphs():
    for n in range(1, 6):
        for d in product(range(-1, n), repeat=n):
            an = ancestors(d)
            if an is None:
                continue
            counts["acyclic"] += 1
            kernel(d)
            potential(d, an)
    # On the two-cycle at c=10 the required two strict inequalities
    # sum to 20 < 13. No choice of potential can repair these fees.
    need(2*10 >= fee(0)+fee(1), "cycle control")


base = runpy.run_path(str(Path(__file__).resolve().parents[1] / "regular-separation/probe.py"))
app, lam, one, redex, I, K, omega, walk = (
    base[k] for k in ("app", "lam", "one", "redex", "I", "K", "omega", "walk"))
lift, subst = (base["old"][k] for k in ("lift", "subst"))


def pair(u, v):
    return lam(1, app(0, lift(u, 1), lift(v, 1)))


def star(t):
    if isinstance(t, int):
        return t
    if redex(t):
        return subst(star(t[0][0]), star(t[1]))
    return tuple(star(u) for u in t)


def normal(t):
    return not any(redex(s) for _, s in walk(t))


def guard(t, i):
    if normal(t):
        return t
    if len(t) == 1:
        return lam(1, guard(t[0], i+1))
    return app(i, guard(t[0], i), guard(t[1], i))


def scott(n):
    t = K
    for _ in range(n):
        t = lam(2, app(0, t))
    return t


def dispatcher(m, side):
    # D = lambda e n. (Theta body) m zero cont
    # Use a known code m in place of the address-to-code program.
    # cont = lambda v w s. (lambda p. p side v) s
    half = lam(2, app(0, app(1, 1, 0)))
    body = lam(4, app(2, app(0, 1), lam(1, app(4, 0, lam(2, app(0, 4)), 1))))
    cont = lam(3, app(pair(side, 2), 0))
    d = lam(2, guard(app(half, half, body, scott(m), K, cont), 1))
    return lam(1, app(0, I, d, I, 0))


def trace(k, m, side):
    n = lam(1, app(0, *([I]*(k+1))))
    u = lam(1, app(0, I))
    for _ in range(k):
        u = lam(1, app(u, 0, I))
    need(star(u) == n, "one-round index")
    tag = pair(n, K if side == omega else I)
    program = dispatcher(m, side)
    need(normal(program), "dispatcher normality")
    t = app(n, I, program, n, tag)
    while len(t) == 2:
        need(t[1] == tag, "lost final tag")
        q, path = t, ()
        while len(q) == 2 and not redex(q):
            path += (0,)
            q = q[0]
        need(redex(q), "head progress")
        if k >= -2:
            need(sum(redex(s) for _, s in walk(t)) == 1, "prefix shortcut")
            counts["serial_steps"] += 1
            k -= 1
        t = one(t, path)
        counts["head_steps"] += 1
        need(counts["head_steps"] < 20000, "trace fuel")
    need(k == -3, "early binder")
    cont = lam(3, app(pair(side, 2), 0))
    installed = subst(guard(cont, 0), I)
    expected = subst(subst(installed[0], scott(m))[0], tag)
    need(t == expected, "nonliteral accumulator or leftover computation")
    # Remove administrative identities by full developments. The
    # divergent sample tag only reduces to itself.
    goal = pair(side, scott(m))
    for _ in range(20):
        if t == goal:
            break
        t = star(t)
        counts["packet_steps"] += 1
    need(t == goal, "wrong code at first binder")
    counts["dispatches"] += 1


def check():
    graphs()
    for k, m, side in product((0, 1, 5, 17), range(4), (I, omega)):
        trace(k, m, side)
    print(json.dumps(counts, sort_keys=True))


STDIN = r"""import Init
namespace Histories
set_option autoImplicit false

def fee (i : Nat) := (i+2)*(i+2)

def loss (c : Nat) (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => loss c a n + (if a n then c+1-fee n else 0)

def w (a : Nat → Bool) (c : Nat) := c + loss c a c

theorem upper (a : Nat → Bool) (c n : Nat) : loss c a n ≤ n*(c+1) := by
  induction n with
  | zero => simp [loss]
  | succ n ih =>
    rw [loss, Nat.succ_mul]
    split <;> omega

theorem bounds (a : Nat → Bool) (c : Nat) : c ≤ w a c ∧ w a c < fee c := by
  have h := upper a c c
  unfold w fee
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at *
  omega

variable {a b : Nat → Bool} {i : Nat}

theorem mono (m : ∀ j, a j = true → b j = true) (c n : Nat) :
    loss c a n ≤ loss c b n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [loss, loss]
    specialize m n
    cases e : a n <;> cases f : b n <;> simp_all <;> omega

theorem extra (m : ∀ j, a j = true → b j = true) (x : a i = false)
    (y : b i = true) (c n : Nat) (lt : i < n) :
    loss c a n + (c+1-fee i) ≤ loss c b n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loss, loss]
    by_cases e : i = n
    · subst n
      have h := mono m c i
      simp [x,y]
      omega
    · specialize ih (by omega)
      specialize m n
      cases u : a n <;> cases v : b n <;> simp_all <;> omega

theorem old (m : ∀ j, a j = true → b j = true) (x : a i = false)
    (y : b i = true) (c : Nat) :
    w a c + c < w b c + fee i := by
  unfold w
  by_cases e : i < c
  · have h := extra m x y c c e
    omega
  · have h := mono m c c
    unfold fee
    simp only [Nat.add_mul, Nat.mul_add]
    omega

#print axioms bounds
#print axioms old
end Histories"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        check()
    else:
        raise SystemExit("usage: trace.py [--stdin]")
