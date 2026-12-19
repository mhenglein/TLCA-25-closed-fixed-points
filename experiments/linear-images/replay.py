"""Finite replays for notes/linear-images.md. No search for fixed terms."""
from functools import cache
from itertools import count, product
from pathlib import Path
import runpy
import sys


def check(test):
    if not test:
        raise AssertionError("linear image control")


def beta_tests():
    lab = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                            "labelled-cut/trace.py"))
    app, lam, label, step, plain = (lab[k] for k in
                                    ("app", "lam", "label", "step", "plain"))
    redex = lab["probe"]["redex"]

    def spine(t):
        arity = 0
        while isinstance(t, tuple) and len(t) == 2:
            t = t[0]
            arity += 1
        return t, arity

    def used(t):
        if isinstance(t, int):
            return {t}
        if len(t) == 2:
            check(not redex(t))
            return used(t[0]) | used(t[1])
        body = used(t[0])
        check(0 in body)
        return {x-1 for x in body if x}

    def turn(start, end, arities, binders=0):
        t = label(lam(binders, start), count())
        for index, arity in enumerate(arities):
            v = plain(t)
            for _ in range(binders):
                v = v[0]
            op, n = spine(v)
            check(arity == n and n > 0)
            if n == binders+2:
                check(op == (d if index == 0 else (j if binders else i)))
            t = step(t, (0,) * (binders+n-1))
        check(plain(t) == lam(binders, end))

    # None denotes the example with the exchange law.
    controls = [None, 0, 1, 2, 3, 4, 5, 6, 8, 9, 15]
    for period in controls:
        def h(z):
            return app(2, app(2, 3, z), 3)

        i = lam(2, app(0, 1, 1))
        if period is None:
            body = app(2, app(2, 0, 1), 3)
        else:
            y = 0
            for _ in range(period+1):
                y = h(y)
            body = h(app(2, h(1), y))
        j = lam(4, body)
        d = lam(2, app(0, app(1, 1, i), app(1, 1, j)))
        check(d != j and not used(d))
        a = app(d, d, i)

        def c(x, y):
            return app(d, d, j, x, y)

        def full(z):
            return c(c(a, z), a)

        if period is None:
            result = c(c(0, 1), a)
        else:
            y = 0
            for _ in range(period+1):
                y = full(y)
            result = full(c(full(1), y))
        turn(a, c(a, a), (2, 1, 2, 1))
        turn(c(1, 0), result, (4, 3, 4, 3, 2, 1), 2)

        # Inspect the literal two open paths, without using an evaluator for
        # the abstract left/right action in place of those paths.
        def read(t):
            if isinstance(t, int):
                return {t: 0}
            if t == a:
                return {}
            x, y = t[0][1], t[1]
            check(t == c(x, y))
            ans = {}
            for delta, field in [(1, x), (0, y)]:
                for name, val in read(field).items():
                    check(name not in ans)
                    ans[name] = delta+val if period is None else delta-val
            return ans

        expected = {1: 0, 0: 2} if period is None else {1: 0, 0: -period}
        actual = read(result)
        shift = {k: actual[k]-v for k, v in read(c(1, 0)).items()}
        check(shift == expected)
        check(read(c(0, a) if period is None else full(0)) == {0: 1})
    print(len(controls), "templates,", 10*len(controls), "checked beta steps")

    rotations = [2, 3, 4, 5, 6, 7, 8, 10, 12]
    weight_cases = 0
    for n in rotations:
        # Zero-based child positions. The first edge contributes 1.
        iv, cv = n+1, n
        xs = tuple(reversed(range(n)))
        rot = xs[-1:]+xs[:-1]
        i = lam(2, app(0, *([1]*n)))
        j = lam(n+2, app(cv, app(cv, *rot), *([iv]*(n-1))))
        d = lam(2, app(0, app(1, 1, i), app(1, 1, j)))
        check(d != j and not used(d))
        a = app(d, d, i)

        def node(*children):
            check(len(children) == n)
            return app(d, d, j, *children)

        turn(a, node(*([a]*n)), (2, 1, 2, 1))
        expected = node(node(*rot), *([a]*(n-1)))
        turn(node(*xs), expected, (n+2, n+1, n+2, n+1, *range(n, 0, -1)), n)
        for bits in range(1, 1 << n):
            positions = {i for i in range(n) if (bits >> i) & 1}
            moved = {(i+1) % n for i in positions}
            for prefix in range(n):
                before = {(i-prefix) % n for i in positions}
                after = {(i-prefix-1) % n for i in moved}
                under_h = {(i-prefix-1) % n for i in positions}
                check(before == after)
                check((before == under_h) == (len(positions) == n))
                weight_cases += 1
        for k in range(n):
            check((1 + 1 - ((k+1) % n) - (1-k)) % n == 0)
    print(len(rotations), "rotation templates,", sum(n+8 for n in rotations),
          "checked beta steps,", weight_cases, "sets and prefix weights")


def arity_tests():
    # Every cycle relabelling is checked by following its permutation,
    # including powers with a factor in common with the leaf period.
    from math import gcd
    cases = 0
    for d in range(1, 25):
        for k in range(1, 37):
            h = gcd(d, k)
            for c in range(2, 13):
                r = next(j for j in range(1, d*c+1)
                         if (k*j-h) % d == 0 and gcd(j, c) == 1)
                check(len({j*r % c for j in range(c)}) == c)
                check(gcd(h*c, d) == gcd(k*c, d))
                cases += 1
    print(cases, "cycle relabellings")
    # A ternary root with children {0,1}, {2}, {3}. The original
    # partition need not be invariant even though the union is laminar.
    origin = {frozenset({0, 1})}
    moved = {frozenset({(x+2) % 4 for x in s}) for s in origin}
    check(origin != moved and all(not (s & t) for s in origin for t in moved))
    union = origin | moved
    check({frozenset({(x+2) % 4 for x in s}) for s in union} == union)


# Free binary trees, abstracting only the unit-free part of the argument.
# Shape 0 is a leaf. Enumerate every ordered shape once.
@cache
def shapes(n):
    return (0,) if n == 1 else tuple(
        (l, r) for i in range(1, n)
        for l in shapes(i) for r in shapes(n-i))


@cache
def matches(s, t):
    """All leaf bijections preserving the unoriented clusters."""
    if not s or not t:
        return ((((), (), None),),) if s == t else ()
    out = []
    for swap in (0, 1):
        for l, r in product(matches(s[0], t[swap]), matches(s[1], t[1-swap])):
            parts = ((0, swap, l), (1, 1-swap, r))
            edges = tuple(((i,)+u, (j,)+v, z)
                          for i, j, branch in parts for u, v, z in branch)
            out.append((((), (), swap),)+edges)
    return tuple(out)


def palette(d, mask):
    # An operation and its opposite form two d-cycles interchanged by
    # taking the opposite. Optionally include cycles on which the opposite
    # acts as the half turn, and a symmetric constant operation.
    types = [(d, None)]
    for j in range(3):
        k = 1 << j
        if mask & k and d % (2*k) == 0:
            types.append((2*k, k))
    if mask & 8:
        types.append((1, 0))
    return tuple(types)


@cache
def actions(types):
    shift, opp = {}, {}
    for i, (n, twist) in enumerate(types):
        for t, side in product(range(n), range(2 if twist is None else 1)):
            key = (i, t, side)
            shift[key] = (i, (t+1) % n, side)
            opp[key] = ((i, t, 1-side) if twist is None
                        else (i, (t+twist) % n, 0))
    return shift, opp


def cycles(edges):
    rest = {u: (v, swap) for u, v, swap in edges}
    out = []
    while rest:
        start = curr = next(iter(rest))
        route = []
        while curr in rest:
            curr, swap = rest.pop(curr)
            route.append(swap)
        check(curr == start)
        out.append(tuple(route))
    return frozenset(out)


@cache
def available(route, d, types):
    if route[0] is None:
        return len(route) % d == 0
    shift, opp = actions(types)
    for start in shift:
        curr = start
        for swap in route:
            curr = shift[curr]
            if swap:
                curr = opp[curr]
        if curr == start:
            return True
    return False


def form(d, types, n):
    """Build the witness independently, then canonicalize both readings."""
    shift, opp = actions(types)

    def step(p, k):
        return advance(shift, p, k)

    def make(k):
        if k == d:
            return (0,)
        p = next(t for t in shift if step(t, k) == opp[t])
        sub = make(2*k)
        return p, sub, act(sub, k)

    def act(t, exponent):
        if len(t) == 1:
            return (t[0]+exponent) % d,
        p, l, r = t
        return step(p, exponent), act(l, exponent), act(r, exponent)

    def canon(t):
        if len(t) == 1:
            return (0, t[0])
        p, l, r = t
        a, b = canon(l), canon(r)
        return min((1, p, a, b), (1, opp[p], b, a))

    t = make(1)
    check(canon(t) == canon(act(t, 1)))
    check(n == d)


def advance(shift, p, k):
    for _ in range(k):
        p = shift[p]
    return p


def tree_tests():
    all_routes = {}
    shape_count = automorphisms = 0
    for n in range(1, 9):
        all_routes[n] = set()
        for s in shapes(n):
            shape_count += 1
            for edges in matches(s, s):
                automorphisms += 1
                all_routes[n].add(cycles(edges))
    cases = positive = 0
    for d in range(1, 17):
        for types in sorted({palette(d, i) for i in range(16)}, key=str):
            cases += 1
            found = [n for n, graphs in all_routes.items()
                     if any(all(available(r, d, types) for r in routes)
                            for routes in graphs)]
            shift, opp = actions(types)
            tests = (d <= 8 and (d & (d-1)) == 0
                     and all(any(advance(shift, p, 2**j) == opp[p] for p in shift)
                             for j in range(d.bit_length()-1)))
            check(bool(found) == tests)
            if found:
                positive += 1
                check(all(n % d == 0 for n in found))
                form(d, types, min(found))
    print(shape_count, "ordered shapes,", automorphisms, "automorphisms")
    print(cases, "actions and palettes,", positive, "have a witness of size <= 8")


LEAN = r'''import Std
namespace LinearImages

universe u
variable {α : Type u}

def run (h : α → α) : Nat → α → α
| 0, x => x
| n+1, x => h (run h n x)

theorem commute (h : α → α) (n : Nat) (x : α) :
    run h n (h x) = h (run h n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg h ih

-- The control has a genuine power law, even before restriction to the image.
theorem cycle (d : Nat) (h v l : α → α)
    (hv : ∀ x, h x = v (l x))
    (vv : ∀ x, v x = h (v (h x)))
    (ll : ∀ x, l x = h (l (h (run h d x)))) :
    ∀ x, run h d (h x) = h x := by
  have mid (x : α) : run h d (h (h x)) = h (h x) := by
    rw [commute, commute]
    calc
      h (h (run h d x)) = v (l (h (run h d x))) := hv _
      _ = h (v (h (l (h (run h d x))))) := vv _
      _ = h (v (l x)) := by rw [← ll x]
      _ = h (h x) := by rw [← hv x]
  intro x
  have deep : h x = h (h (v (h (h (l x))))) := by
    calc
      h x = v (l x) := hv _
      _ = h (v (h (l x))) := vv _
      _ = h (h (v (h (h (l x))))) := congrArg h (vv _)
  exact (congrArg (run h d) deep).trans ((mid _).trans deep.symm)

-- Values in the application may be taken in the retract. No injectivity
-- of the products and no equation on the double exceptional input.
def combine (h : α → α) (m : α → α → α) (x : α) := m x (h x)

theorem halve (h : α → α) (m : α → α → α) (x : α)
    (hx : h (h x) = x) (exchange : h (m x (h x)) = m (h (h x)) (h x)) :
    h (combine h m x) = combine h m x :=
  exchange.trans (congrArg (fun z => m z (h x)) hx)

def square (h : α → α) (x : α) := h (h x)

def fold (h : α → α) : List (α → α → α) → α → α
| [], x => x
| m :: ms, x => combine h m (fold (square h) ms x)

def Tests (a b : α) (h : α → α) : List (α → α → α) → Prop
| [] => True
| m :: ms => (∀ x y, h (m x y) = m (h y) (h x)) ∧
    m a a = a ∧ m b a = b ∧ m a b = b ∧ Tests a b (square h) ms

def endAction (h : α → α) : Nat → α → α
| 0, x => h x
| n + 1, x => endAction (square h) n x

theorem folded (a b : α) (ms : List (α → α → α))
    (h : α → α) (test : Tests a b h ms) (x : α)
    (ret : endAction h ms.length x = x) :
    h (fold h ms x) = fold h ms x := by
  induction ms generalizing h with
  | nil => exact ret
  | cons m ms ih =>
    rcases test with ⟨ex, _, _, _, tail⟩
    exact halve h m _ (ih (square h) tail ret) (ex _ _)

-- The same recursion with a potentially different value in each leaf.
def read (h : α → α) : List (α → α → α) → (List Bool → α) → α
| [], f => f []
| m :: ms, f => m (read (square h) ms (fun w => f (false :: w)))
                   (h (read (square h) ms (fun w => f (true :: w))))

theorem constant (ms : List (α → α → α)) (h : α → α) (x : α) :
    read h ms (fun _ => x) = fold h ms x := by
  induction ms generalizing h with
  | nil => rfl
  | cons m ms ih =>
    exact congrArg (combine h m) (ih (square h))

def atOne (a b : α) : List Bool → List Bool → α
| [], [] => b
| false :: v, false :: w => atOne a b v w
| true :: v, true :: w => atOne a b v w
| _, _ => a

theorem tested (a b : α) (v w : List Bool) :
    (v = w → atOne a b v w = b) ∧ (v ≠ w → atOne a b v w = a) := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨fun _ => rfl, fun ne => (ne rfl).elim⟩
    | cons j w => exact ⟨(fun h => nomatch h), fun _ => rfl⟩
  | cons i v ih =>
    cases w with
    | nil => cases i <;> exact ⟨(fun h => nomatch h), fun _ => rfl⟩
    | cons j w =>
      cases i <;> cases j
      · exact ⟨fun eq => (ih w).1 (List.cons.inj eq).2,
             fun ne => (ih w).2 (fun eq => ne (congrArg (List.cons false) eq))⟩
      · exact ⟨(fun h => nomatch h), fun _ => rfl⟩
      · exact ⟨(fun h => nomatch h), fun _ => rfl⟩
      · exact ⟨fun eq => (ih w).1 (List.cons.inj eq).2,
             fun ne => (ih w).2 (fun eq => ne (congrArg (List.cons true) eq))⟩

theorem arms (a b : α) (ms : List (α → α → α))
    (h : α → α) (test : Tests a b h ms) (ha : h a = a) (hb : h b = b) :
    read h ms (fun _ => a) = a ∧
    ∀ v : List Bool, v.length = ms.length →
      read h ms (atOne a b v) = b := by
  induction ms generalizing h with
  | nil =>
    constructor
    · rfl
    intro v hv
    cases v with
    | nil => rfl
    | cons _ _ => exact (Nat.noConfusion hv)
  | cons m ms ih =>
    rcases test with ⟨_, aa, ba, ab, tail⟩
    obtain ⟨base, one⟩ := ih (square h) tail
      ((congrArg h ha).trans ha) ((congrArg h hb).trans hb)
    constructor
    · exact (congrArg (combine h m) base).trans ((congrArg (m a) ha).trans aa)
    intro v hv
    cases v with
    | nil => exact (Nat.noConfusion hv)
    | cons i w =>
      have hw : w.length = ms.length := Nat.succ.inj hv
      cases i with
      | false =>
        exact (congr (congrArg m (one w hw)) ((congrArg h base).trans ha)).trans ba
      | true =>
        exact (congr (congrArg m base) ((congrArg h (one w hw)).trans hb)).trans ab

#print axioms cycle
#print axioms folded
#print axioms constant
#print axioms tested
#print axioms arms

end LinearImages'''


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif not sys.argv[1:]:
        beta_tests()
        arity_tests()
        tree_tests()
    else:
        raise SystemExit("usage: replay.py [--stdin]")
