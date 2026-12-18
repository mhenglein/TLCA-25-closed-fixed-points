"""Controls for notes/pin-interpolation.md. No oracle for beta or nontermination."""
from itertools import combinations, product, permutations
from pathlib import Path
import runpy
import sys

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print("""import Std
namespace PinInterpolation
set_option autoImplicit false
abbrev V := Option Nat
def branch (s : V) (i : Nat) (r : V) : V :=
  if s = some 0 then some i else
  if s = some 1 then r else if some i = r then r else none

def search (xs : List (V × Nat)) (r : V) : V :=
  xs.foldr (fun p t => branch p.1 p.2 t) r

theorem earlier {xs : List (V × Nat)} {k : Nat}
    (h : ∀ p ∈ xs, p.2 = k ∨ p.1 = some 1) :
    search xs (some k) = some k := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    change branch p.1 p.2 (search xs (some k)) = _
    rw [ht]
    rcases h p (List.mem_cons_self ..) with e | e
    · simp [branch,e]
    · simp [branch,e]

theorem required {s r : V} {i k : Nat} (noHit : s ≠ some 0)
    (h : branch s i r = some k) : r = some k := by
  simp only [branch, if_neg noHit] at h
  split at h
  · exact h
  · split at h
    · exact h
    · contradiction

theorem noLabel (joint : Nat → Nat → Nat → Prop)
    (progress : ∀ j i n, joint j i n → ∃ m < n, joint (j+1) i m)
    (j i n : Nat) : ¬joint j i n := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    intro h
    obtain ⟨m,lt,q⟩ := progress _ _ _ h
    exact ih m lt (j+1) q

#print axioms earlier
#print axioms required
#print axioms noLabel
end PinInterpolation""")
    raise SystemExit


def require(ok):
    if not ok:
        raise AssertionError


values = (None, 0, 1)
assignments = tuple(product(values, repeat=2))
rows = tuple(product(assignments, (0, 1)))


def choose(s, a, b):
    if s == 0:
        return a
    if s == 1:
        return b
    return a if a == b else None


def step(row, query, r):
    if row is None:  # blank
        return choose(1, 0, r)
    p, i = row
    s = 0
    for d, x in zip(p, query, strict=True):
        if d is not None:
            s = choose(None if x is None else int(x != d), s, 1)
    return choose(s, i, r)


def tables():
    total = histories = trials = 0
    small = set()
    for n in range(5):
        for table in combinations(rows, n):
            # Direct matching on all partial tuples. Full assignments witness
            # any compatibility failure. The program uses no such predicate.
            answers = [{i for p, i in table if all(a is None or a == b
                        for a, b in zip(p, q, strict=True))} for q in assignments]
            if any(len(s) > 1 for s in answers):
                continue
            total += 1
            semantic = tuple(next(iter(s), None) for s in answers)
            if n <= 2:
                small.add(semantic)
            for order in permutations(table):
                histories += 1
                for q, result in zip(assignments, semantic, strict=True):
                    for r in (values if result is not None else (None,)):
                        for row in reversed(order):
                            r = step(row, q, step(None, q, r))
                        require(r == result)
                        trials += 1
    print("tables, orders, queries including tail choices", total, histories, trials)
    minor = 0
    for a, b in product(small, repeat=2):
        f = dict(zip(assignments, zip(a, b, strict=True), strict=True))
        low = f[f[None, None]]
        require(f[low] == low)
        two = {f[f[x]] for x in assignments}
        require(all(all(m is None or m == n for m, n in zip(low, v, strict=True))
                    for v in two))
        require((None not in low) == (len(two) == 1 and None not in next(iter(two))))
        minor += None in low
    print("distinct small functions, pairs, unresolved", len(small), len(small)**2, minor)


def supports():
    count = 0
    # Masks for nonempty subsets of four positions. Record agreeing
    # supports on full assignments once, then test their subfamilies.
    assignments4 = [(m, 15 ^ m) for m in range(16)]
    masks = [(sum(1 << (k - 1) for k in range(1, 16) if k & a == k),
              sum(1 << (k - 1) for k in range(1, 16) if k & b == k))
             for a, b in assignments4]
    for bits in range(1, 1 << 15):
        chosen = [j+1 for j in range(15) if bits & (1 << j)]
        safe = all(i & j for i, j in combinations(chosen, 2))
        require(safe == all(not (bits & x and bits & y) for x, y in masks))
        count += safe
    print("nonempty families, consistent", (1 << 15)-1, count)


# Literal tests with named and de Bruijn substitution checked on every step.
src = Path(__file__).resolve().parents[1] / "changing-arguments/trace.py"
env = runpy.run_path(str(src))
app, lam, redex, one, walk, code, I, O, half, call, headpath = (
    env[x] for x in "app lam redex one walk code I O half call headpath".split())


def bind(names, body):
    return names, body, None


def compile_term(t, stack=()):
    if isinstance(t, int):
        require(0 <= t < len(stack))
        return t
    if isinstance(t, str):
        return stack.index(t)
    if len(t) == 3:
        return lam(len(t[0]), compile_term(t[1], tuple(reversed(t[0])) + stack))
    if len(t) == 1:
        return (compile_term(t[0], (None,)+stack),)
    return app(*(compile_term(u, stack) for u in t))


def num(n):
    t = 0
    for _ in range(n):
        t = app(1, t)
    return lam(2, t)


def C(i):
    return bind("rst", app("r", num(i)))


def B(x, y, z):
    return bind(("c0", "c1", "c2"), app("c1", x, y, z))


def G(ds, stage, index):
    return app(ds[2*stage+1], *ds, "a", index)


def H(ds, stage, index, x, tail):
    return app(ds[2*stage], *ds, "a", index, x, tail)


def J(ds, x):
    return bind("a", H(ds, 0, num(0), app("a", x), G(ds, 0, num(0))))


params = tuple("fgFGabcd"[i]+"*" for i in range(8))


def pair(ds, i, k):
    # A sample of each of the four links, with closed divergent wildcard.
    delta = (app(0, 0),)
    wildcard = app(k, I, I, delta, delta)
    v = J(ds, C(2))
    return (B(J(ds, C(0)), v, wildcard), B(J(ds, C(1)), wildcard, v),
            B(wildcard, v, v), bind("rst", app("t", num(1), v)))[i], C(1 if i == 3 else 2)


def supplies():
    succ = bind("uv", app("u", app("k", "u", "v")))
    for i in range(4):
        j = (i+1) % 4
        a, b = pair(params, i, "k")

        def child(x):
            return H(params, j, succ, x, G(params, j, succ))

        f = H(params, i, "k", app("a", a), app(child("y"), "w"))
        g = app(child(app("a", b)), G(params, i, "k"))
        yield compile_term(bind(params+tuple("akyw"), f))
        yield compile_term(bind(params+tuple("ak"), g))


def normal(t):
    return not any(redex(s) for _, s in walk(t))


def literal():
    ds = tuple(supplies())
    require(all(map(normal, ds)))
    for i in range(4):
        k = num(i)
        a, b = pair(ds, i, k)
        left = compile_term(bind("a", H(ds, i, k, app("a", b), G(ds, i, k))))
        right = compile_term(bind("a", H(ds, i, k, app("a", a), G(ds, i, k))))
        for _ in range(12):
            left = one(left, (0,)+headpath(left[0]))
        for _ in range(10):
            right = one(right, (0, 1)+headpath(right[0][1]))
        require(left == right)
    print("normal generators, exact front and back joins", len(ds), 4)

    def W(d, x, y):
        return J(d, B(x, y, y))

    programs = (I, O)
    L = bind(params+tuple("mnxh"), app("h", *(W(params, "x", app(z, "x")) for z in "mn")))
    q = compile_term(bind("j", app("j", L, *ds, *(code(r)[0] for r in programs))))
    require(normal(q))
    # Unrelated non-normal tags, including a call nested inside the left tag.
    a, b = call(code(I), O), app(I, O)
    u = call(q, b)
    t = app(half(q, a), half(q, b))
    n = 0
    while len(t) == 2:
        if n:
            require(t[1] == u)
        t = one(t, headpath(t))
        n += 1
        require(n < 40)
    actual = [one(app(code(r), I), ()) for r in programs]
    expect = compile_term(bind("h", app("h", *(W(ds, u, app(r, u)) for r in actual))))
    require(t == expect)
    print("weak head steps to the literal tuple", n)

    succ = bind("uv", app("u", app("k", "u", "v")))
    rec = app("r", "r", *params, "p", "v", succ, "x")
    answer = J(params, bind("rst", app("r", app("v", "k"))))
    body = J(params, B(app("p", "k", "x"), answer, rec))
    search = compile_term(bind(("r",)+params+tuple("pvkx"), body))
    require(normal(search))
    # Two successive calls, no execution of the test or of its response.
    p, v, k = lam(2, O), (num(2),), num(0)
    for _ in range(2):
        y = app(search, search, *ds, p, v, k, a)
        for _ in range(13):
            require(y[1] == a)
            y = one(y, headpath(y))
        k1 = lam(2, app(1, app(k, 1, 0)))
        rest = app(search, search, *ds, p, v, k1, a)
        expected = J(ds, B(app(p, k, a), J(ds, bind("rst", app("r", app(v, k)))), rest))
        require(y == compile_term(expected))
        k = k1
    print("search calls with input unchanged through every supply", 2)


if __name__ == "__main__":
    tables()
    supports()
    literal()
