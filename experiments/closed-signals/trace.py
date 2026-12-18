"""Literal beta, named operations, finite joins and the history guard.

Use --stdin to print the focused Lean test. Numerical bounds on reductions
are sample limits. The program does not implement the enumerable theory.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path
import json
import runpy
import sys

lib = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                         "regular-separation/probe.py"))
app, lam, walk, one, head, redex, need, omega, I, K = (
    lib[k] for k in "app lam walk one head redex need omega I K".split())
counts = Counter()


def symbol(i):
    # Pairwise distinct closed normal tags, including K and I.
    return app(omega, lam(i+1, i))


h, *letters = [symbol(i) for i in range(12)]
b = letters[:3]
pi = (0, 2, 1)
add, proj, part, band, xor, nand, neg, pick = letters[3:]
tables = (
    (add, 2, 3, lambda x, y: (x+y) % 3),
    (proj, 2, 3, lambda x, y: x),
    (part, 2, 3, lambda x, y: x if x == y else None),
    (band, 2, 2, lambda x, y: x & y),
    (xor, 2, 2, lambda x, y: x ^ y),
    (nand, 2, 2, lambda x, y: 1-(x & y)),
    (neg, 1, 2, lambda x: 1-x),
    (pick, 2, 2, lambda x, y: y),
)
half = lam(1, app(h, app(0, 0)))
seed = app(half, half)
rules = {app(h, u): (b[pi[i]], int(i > 0)) for i, u in enumerate(b)}
# A single S step for a proved infinite-prefix term.
rules[seed] = (b[0], 0)
for op, r, k, table in tables:
    for row in product(range(k), repeat=r):
        n = table(*row)
        if n is not None:
            rules[app(op, *(b[i] for i in row))] = (b[n], 0)


def power(n, u):
    for _ in range(n):
        u = app(h, u)
    return u


def rep(t, path, val):
    if not path:
        return val
    i, *tail = path
    return t[:i] + (rep(t[i], tail, val),) + t[i+1:]


def pathmap(t):
    # Each beta step uses two independent capture-avoiding substitutions.
    for p, u in walk(t):
        if redex(u):
            v = one(t, p)
            if t == v:
                need(u == omega, "unexpected stutter")
            else:
                counts["nonidentity beta edges"] += 1
                yield v, 0
        if u in rules:
            v, m = rules[u]
            counts["extra edges"] += 1
            yield rep(t, p, v), m


@cache
def read(t):
    # Only used on the finite-orbit samples below. This reader knows the
    # tables and the literal seed, and performs NO contextual extra steps.
    if t == seed:
        return 0, None
    if t in b:
        return b.index(t), 0
    if len(t) == 2 and t[0] == h:
        i, d = read(t[1])
        return (None if i is None else pi[i], None if d is None else d+1)
    for op, r, k, table in tables:
        args, u = [], t
        while len(args) < r and isinstance(u, tuple) and len(u) == 2:
            u, v = u
            args.append(v)
        if u == op and len(args) == r:
            row = [read(a)[0] for a in reversed(args)]
            return (table(*row) if all(i in range(k) for i in row) else None, 0)
    p = next(p for p, u in walk(t) if u != omega and redex(u))
    return read(one(t, p))


def cone(t, limit):
    # Minimize the positive charge over the paths actually generated.
    seen, front = {t: 0}, {t: 0}
    for _ in range(limit):
        nxt = {}
        for u, n in front.items():
            for v, m in pathmap(u):
                if n+m < seen.get(v, n+m+1):
                    seen[v] = nxt[v] = n+m
        front = nxt
        if not front:
            break
    return seen


def cases():
    # Include g of an infinite argument, partial application, erasure,
    # duplication, beta steps under a binder, and assembly of an operator.
    for i, j in product(range(3), repeat=2):
        x, y = b[i], b[j]
        yield app(add, x, y)
        yield app(proj, x, app(h, y))
        yield app(part, x, y)
        yield app(lam(2, app(add, 1, 0)), x, y)
        yield app(lam(1, app(add, 0, 0)), app(h, x))
        yield app(lam(1, app(0, y)), app(add, x))
        yield app(lam(1, app(0, I, x)), omega)
        yield app(lam(1, app(proj, 0, y)), x)
        yield app(K, x, app(add, x, y))
    for i in range(3):
        yield app(add, power(i, seed), b[1])
        yield app(add, app(h, b[i]), app(I, seed))
        yield app(proj, seed, b[i])
    yield seed
    yield app(proj, b[0], app(part, b[0], b[1]))
    yield app(proj, b[1], app(part, b[1], b[2]))


def finite():
    # The S rule admits seed by the finite join at h seed plus a prefix.
    need(one(seed, ()) == app(h, seed), "seed join")
    z = seed
    for i in range(1 + len(list(walk(app(h, seed))))):
        z = one(z, (1,)*i)
        need(z == power(i+1, seed), "seed prefix")
        counts["seed prefix"] += 1
    need(read(app(add, seed, b[1])) == (1, 0), "infinite child")
    for index, raw in enumerate(cases()):
        t = power(index % 3, raw)
        value, k = read(t)
        left = cone(t, 6)
        if value is not None:
            need(b[value] in left, "sample missing named exit")
        else:
            need(not any(a in left for a in b), "undefined row named")
        for u in left:
            j, s = read(u)
            need(j == value, "colour")
            if k is not None:
                need(s is not None and s <= k, "depth")
        for d in (1, 2):
            right = cone(power(d, t), 6+d)
            both = left.keys() & right.keys()
            expect = value is not None and (d == 2 or value == 0)
            need(bool(both) == expect, "period on sample")
            counts["period queries"] += 1
            for u in both:
                counts["joins"] += 1
                if value:
                    r = sum(1 for _ in walk(u))
                    need(k is not None and k <= d*r + left[u], "high bound")
                    need(right[u] >= d, "missing positive steps")
                    counts["positive joins"] += 1


def clones():
    # Binary maps of the two colour subsystem. h is not used here.
    inputs = list(product(range(2), repeat=2))
    rows = {}
    for op, size in ((pick, 4), (band, 5), (neg, 6), (xor, 8), (nand, 16)):
        _, arity, _, fn = next(row for row in tables if row[0] == op)
        terms = {tuple([i]*4): b[i] for i in range(2)}
        terms.update({tuple(z[i] for z in inputs): 1-i for i in range(2)})
        while True:
            old = dict(terms)
            for args in product(old, repeat=arity):
                vector = tuple(fn(*v) for v in zip(*args))
                terms.setdefault(vector, app(op, *(old[x] for x in args)))
            if old == terms:
                break
        need(len(terms) == size, "binary closure")
        for vector, expr in terms.items():
            got = [read(head(app(lam(2, expr), b[i], b[j]), 2))[0]
                   for i, j in inputs]
            need(tuple(got) == vector, "table polynomial")
            counts["polynomial evaluations"] += 4
        partial = {tuple(y if take else None for take, y in zip(mask, v))
                   for v in terms for mask in product(range(2), repeat=4)}
        rows[size] = len(partial)
    return rows


def cons(a, x):
    return app(omega, omega, a, x)


def halves(x, y):
    return (lam(2, app(h, app(1, 1, cons(x, 0)))),
            lam(1, cons(y, app(0, 0))))


def strip_cons(t):
    args = []
    while (isinstance(t, tuple) and len(t) == 2 and
           isinstance(t[0], tuple) and t[0][0] == app(omega, omega)):
        args.append(t[0][1])
        t = t[1]
    return args, t


def histories():
    # Let the first half run below pending binders as well as at the root.
    for x, y in product(b, repeat=2):
        d, r = halves(x, y)
        t = app(d, d, app(r, r))
        need(head(t, 2) == app(h, app(d, d, cons(x, app(r, r)))), "body")
        if x == y:
            need(head(t, 2) == app(h, one(t, (1,))), "equality join")
            counts["equal parameter joins"] += 1
        for n, m, outer in product(range(1, 6), range(4), range(3)):
            u = t
            for j in range(m):
                u = one(u, (1,)*(j+1))
            for j in range(n):
                u = one(u, (0,)+(0, 1, 0)*j)
            # After j pending blocks the next step consumes the outer v.
            for j in range(n):
                u = one(u, (1,)*j)
            v = power(outer, u)
            for j in range(n+outer):
                need(v[0] == h, "prefix")
                v = v[1]
            prefix, tail = strip_cons(v[1])
            need(v[0] == app(d, d) and tail == app(r, r), "driver")
            need(prefix == [x]*n + [y]*m, "state")
            if x != y:
                initial = next((i for i, a in enumerate(prefix) if a == y),
                               len(prefix))
                need(initial - (n+outer) == -outer, "drift")
                counts["unequal parameter drifts"] += 1
            counts["pending binder histories"] += 1



def compose(ops, word, i):
    for letter in reversed(word):
        i = ops[letter][i]
    return i


def chosen(ops, w):
    # Independently find the shortest cyclic period and the least rotation.
    k = next(i for i in range(1, len(w)+1) if w[i:]+w[:i] == w)
    u = w[:k]
    v, j = min((u[i:]+u[:i], i) for i in range(k))
    i = next(a for a in range(len(ops[0])) if compose(ops, v, a) == a)
    return compose(ops, u[:j], i)


def words():
    # The orbit pairs are cosets for the three two-element subgroups of
    # the Klein four-group. Also test two distinct constant transformations.
    klein = ((0, 1, 3, 2, 5, 4), (1, 0, 2, 3, 5, 4))
    for ops in (klein, ((0, 0), (1, 1))):
        xs = range(len(ops[0]))
        need(all(any(f[i] != i for f in ops) for i in xs), "common fixed")
        for n in range(1, 9):
            for w in product(range(2), repeat=n):
                i = chosen(ops, w)
                j = chosen(ops, w[1:]+w[:1])
                need(i == chosen(ops, w*3) == ops[w[0]][j], "choice")
                fixed = [a for a in xs if compose(ops, w, a) == a]
                need(i in fixed, "primitive default")
                if ops == klein:
                    size = 6 if sum(w) % 2 == n % 2 == 0 else 2
                    need(len(fixed) == size, "Klein count")
                else:
                    need(fixed == [w[0]], "constant count")
                counts["words with suffix test"] += 1

    # Instantiate both letters, and the six names, by actual lambda syntax.
    letters = [symbol(i) for i in (0, 1)]
    names = [symbol(j) for j in range(2, 8)]
    trans = {app(letters[i], names[j]): names[op[j]]
             for i, op in enumerate(klein) for j in range(6)}

    def wrap(w, t):
        for i in reversed(w):
            t = app(letters[i], t)
        return t

    def step_at(u, p, extra=None):
        v = u
        for a in p:
            v = v[a]
        if extra and v in extra:
            return rep(u, p, extra[v])
        return rep(u, p, trans[v])

    for n in range(1, 5):
        for w in product(range(2), repeat=n):
            for i in range(6):
                t = wrap(w, names[i])
                for j in reversed(range(n)):
                    t = step_at(t, (1,)*j)
                need(t == names[compose(klein, w, i)], "literal action")
                counts["literal word actions"] += 1

    # An arbitrarily long input word is NOT enough. Approve the driver
    # at its own word v. Use that single licensed contraction under w's
    # compressed blocks to make a join at a different default.
    for w, v in (((0, 0), (1,)), ((0, 1, 0, 1), (0,)), ((1, 1), (0, 1))):
        a, c = chosen(klein, w), chosen(klein, v)
        need(a != c == compose(klein, w, c), "wrong default control")
        d = lam(1, wrap(v, app(0, 0)))
        z = app(d, d)
        need(one(z, ()) == wrap(v, z), "infinite word")
        # The single raw beta step repeats under every prefix of v-blocks.
        bound = len(v)*sum(1 for _ in walk(wrap(v, z)))
        q = 1 + bound//len(v)
        need(len(v)*q > bound, "threshold arithmetic")
        counts["distinct stream defaults"] += 1
        L = lam(1, wrap(w, 0))
        for m in range(1, 6):
            t = z
            for _ in range(m):
                t = app(L, t)
            left = one(step_at(t, (1,)*m, {z: names[c]}), ())
            p = (1,)*len(w)
            right = step_at(wrap(w, t), p+(1,)*m, {z: names[c]})
            inner = p+(1,)*(m-1)
            right = one(right, inner)
            for j in reversed(range(len(w))):
                right = step_at(right, inner+(1,)*j)
            need(left == right, "join")
            r = left
            for j in range(1, m):
                r = one(r, p*j)
            need(r == wrap(w*m, names[c]), "shared word")
            site, = (path for path, u in walk(left) if u == names[c])
            need(sum(site) == len(w)+m-1, "terminal right depth")
            need(len(w)*m == len(w)*(sum(site)-len(w)+1), "sharp shared cut")
            n = next(i for i in range(len(w)*len(v)//gcd(len(w), len(v)))
                     if w[i % len(w)] != v[i % len(v)])
            need(n < len(w)+len(v), "mismatch")
            counts["different-default joins"] += 1


def run():
    finite()
    rows = clones()
    histories()
    words()
    return {"bounds": "finite syntax checks only",
            "binary operations -> partial restrictions": rows,
            "checked": dict(sorted(counts.items()))}


LEAN = r"""
import Std
namespace ClosedSignals

-- a,b delimit a lexical interval before the first entry into the name.
-- Either it lies in the d-unit prefix or it has a translated mate.
inductive Trace (d : Nat) : Nat → Nat → Nat → Prop where
  | done {a} : Trace d a a 0
  | next {a b s k} : a ≤ b →
    (b ≤ d ∨ (d ≤ a ∧ ¬ (a - d < a ∧ a < b - d ∧ b - d < b))) →
    Trace d b s k → Trace d a s (k+1)

theorem cut {d a s k} (hd : 0 < d) (t : Trace d a s k) :
    s ≤ a + d*k := by
  induction t with
  | done => simp
  | next h h' _ ih =>
    rw [Nat.mul_succ]
    omega

-- The finite joins below have two possibly different sources.
-- L x means x is convertible to a data name.
variable {A : Type}
inductive Path (r : A → A → Prop) : A → A → Prop where
  | id {x} : Path r x x
  | more {x y z} : r x y → Path r y z → Path r x z

variable {r : A → A → Prop} {x y z : A}
variable (L : A → Prop) (D : A → Nat → Prop)

theorem project (back : ∀ a b n, r a b → D b n → D a n)
    (p : Path r x z) {n} (h : D z n) : D x n := by
  induction p with
  | id => exact h
  | more u _ ih => exact back _ _ _ u (ih h)

theorem forward (inheritL : ∀ a b, r a b → L b → L a)
    (drop : ∀ a b n, r a b → D a n → D b n ∨ L a)
    (p : Path r x z) {n} (h : D x n) : D z n ∨ L x := by
  induction p with
  | id => exact .inl h
  | more u _ ih =>
    rcases drop _ _ _ u h with v | v
    · exact (ih v).imp_right (inheritL _ _ u)
    · exact .inr v

theorem exhaust (d : Nat) (hd : 0 < d) (bound : Nat)
    (back : ∀ a b n, r a b → D b n → D a n)
    (inheritL : ∀ a b, r a b → L b → L a)
    (drop : ∀ a b n, r a b → D a n → D b n ∨ L a)
    (p : Path r x z) (q : Path r y z)
    (base : D z 0) (mono : ∀ a m n, m ≤ n → D a n → D a m)
    (grow : ∀ n, D x n → D y (n+d))
    (can : L y → L x)
    (rule : D z (bound+1) → L x) : L x := by
  apply Classical.byContradiction
  intro h
  have all : ∀ n, D z n := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      have more := grow n (project D back p ih)
      apply mono z (n+1) (n+d) (by omega)
      exact (forward L D inheritL drop q more).resolve_right (fun c => h (can c))
  exact h (rule (all _))

#print axioms cut
#print axioms exhaust
end ClosedSignals
"""

if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        need(not sys.argv[1:], "arguments")
        print(json.dumps(run(), indent=2))
