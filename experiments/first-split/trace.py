"""One-round comparisons, guarded readers and depth arithmetic in finite controls."""
import json
from functools import cache
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs/trace.py"))
var, lam, app, sub, step, at, get, I = (
    beta[k] for k in "var lam app sub step at get I".split())
sys.setrecursionlimit(24000)

a, p, q, t, w, v, s, j, x, y, r, b, i, hole = map(var, "a p q t w v s j x y r b i hole".split())
K, E = lam("l h", var("l")), lam("l h", var("h"))
zero = lam("u", app(var("u"), I))


def iterate(n, fn, z):
    for _ in range(n):
        z = fn(z)
    return z


def successor(n):
    return lam("u", app(n, var("u"), I))


def layer(z, f=p, g=q):
    return lam("a", app(f, f, g, a, zero, app(a, z), app(g, f, g, a, zero)))


def call(f=p, g=q):
    d = lam("s j a", app(j, f, f, g, a, zero, app(a, app(j, s, s, j)), app(j, g, f, g, a, zero)))
    return app(d, d, I)


def pair(m, n):
    return lam("c", app(var("c"), m, n))


def Z(L, m):
    def cells(c):
        return pair(x, pair(L(x), app(c, c, L(L(x)))))
    h = lam("b x", cells(b))
    return app(lam("x", cells(h)), m)


@cache
def coat(m):
    if m.op == "var":
        return m
    if m.op == "lam":
        return lam(m.x, coat(m.y))
    return app(i, coat(m.x), coat(m.y))


def read(m, k):
    return app(iterate(2*k, lambda u: app(u, E), m), K)


def batch(t, chosen):
    """One parallel derivation, selecting redexes by their original nodes."""
    @cache
    def go(m):
        if m.op == "var":
            return m
        if m.op == "lam":
            return lam(m.x, go(m.y))
        if m in chosen:
            assert m.x.op == "lam"
            return sub(go(m.x.y), m.x.x, go(m.y))
        return app(go(m.x), go(m.y))
    return go(t)


@cache
def clear(t):
    """Remove all applications of I in one round on guarded data."""
    if t.op == "var":
        return t
    if t.op == "lam":
        return lam(t.x, clear(t.y))
    if t.x is I:
        return clear(t.y)
    return app(clear(t.x), clear(t.y))


def until(m, end, bound):
    for n in range(bound+1):
        if m is end:
            return n
        m = step(m)
    raise AssertionError("missing endpoint")


def guarded_reader(k):
    def L(z):
        return lam("a", app(a, z))
    d = lam("s j", L(app(s, s, j)))
    P = app(d, d, I)
    inner = lambda m: sub(coat(L(hole)), "hole", m)
    raw = lam("i", iterate(10, inner, read(Z(inner, coat(P)), k)))
    target = lam("i", coat(iterate(10+2*k, L, P)))
    assert target.normal and not target.free
    before = until(read(Z(inner, coat(P)), k), iterate(2*k, inner, coat(P)), 40*k+25)
    assert iterate(before, lambda m: at(m, "d"+"dr"*10, step), raw) is target
    opened = clear(step(app(raw, I)))
    assert opened is iterate(10, L, read(Z(L, P), k))
    assert clear(step(app(target, I))) is iterate(10+2*k, L, P)
    assert iterate(before, lambda m: at(m, "dr"*10, step), opened) is iterate(10+2*k, L, P)
    return before

def position(term):
    assert "hole" in term.free
    if term is hole:
        return ""
    if term.op == "lam":
        return "d"+position(term.y)
    left = "hole" in term.x.free
    assert left != ("hole" in term.y.free)
    return ("l"+position(term.x)) if left else ("r"+position(term.y))


def trial(k, delay):
    # Actual normal six-argument front. This control substitutes a normal
    # protected body for the syntax-producing machine. There is no second release.
    payload = iterate(20, layer, read(Z(layer, call()), k))
    V = app(iterate(delay, lambda u: app(u, I), app(t, I)), lam("i", coat(payload)), I)
    s1 = successor(t)
    child = app(p, p, q, a, s1, w, app(q, p, q, a, s1))
    f = lam("p q a t w v", app(p, p, q, a, t, app(a, V), app(child, v)))
    g = lam("p q a t", app(app(p, p, q, a, s1, app(a, I), app(q, p, q, a, s1)),
                           app(q, p, q, a, t)))
    assert f.normal and g.normal and not f.free and not g.free
    B = lambda u: layer(u, f, g)
    P = call(f, g)
    assert clear(step(step(P))) is B(P)
    z = Z(B, P)
    W2 = pair(P, pair(B(P), Z(B, B(B(P)))))
    # The internal A A occurs just under the stream's binder.
    aa = get(z, "lddrdrl")
    shifts = {z, aa}
    assert batch(z, shifts) is W2

    def C(u, l):
        n = successor(zero)
        tail = app(app(f, f, g, a, n, app(a, l), app(g, f, g, a, n)), app(g, f, g, a, zero))
        return lam("a", app(f, f, g, a, zero, app(a, u), tail))

    def Y(m):
        return iterate(20, B, read(m, k))

    half = lam("r y", C(Y(y), app(r, r, pair(P, pair(P, y)))))
    T = lambda m: app(half, half, m)
    assert step(step(T(z))) is C(Y(z), T(pair(P, pair(P, z))))

    H = [B(hole)]
    rules = [("d", step)]*6 + [("dlrr", step)]*(delay+4) + [("dlrr", clear)]
    for path, fn in rules:
        H.append(at(H[-1], path, fn))
    assert H[-1] is C(Y(z), hole)

    def stack(fields, last):
        for field in reversed(fields):
            last = sub(field, "hole", last)
        return last

    W = stack(H[1:-1], T(z))
    U = stack(H[2:], T(W2))

    def across(start, source):
        # Independent forward construction from actual positions in the
        # nested term. Each parallel group is internal to its own context.
        slots = []
        current = ""
        for h in range(start, len(rules)):
            path, fn = rules[h]
            action = current+path
            if fn is step:
                while get(source, action).x.op == "app":
                    action += "l"
                assert get(source, action).x.op == "lam"
            else:
                assert "hole" not in get(H[h], path).free
            slots.append((action, fn))
            current += position(H[h])
        assert get(source, current) is T(z)
        source = at(source, current+"r", lambda u: batch(u, shifts))
        for path, fn in reversed(slots):
            if fn is step:
                assert get(source, path).x.op == "lam"
            source = at(source, path, fn)
        return source

    assert not W.free and not U.free
    assert across(0, B(W)) is sub(H[1], "hole", U)
    assert across(1, W) is U
    for level in range(k+3):
        target = iterate(2*max(0, k-level), B, P)
        for initial in (z, W2):
            stream = iterate(2*level, lambda u: pair(P, u), initial)
            until(read(stream, k), target, 40*k+30)
    return [k, delay, len(rules), guarded_reader(k)]

def depths():
    # Check both the optimum and the first disagreement on the two
    # shifted displays. Arithmetic controls use M as a parameter.
    runs = 0
    for shift in range(2, 29):
        for M in (0, 1, 30, 400):
            for excess in (1, 4, 18):
                k = M+shift+21+excess
                d = shift+k+20
                threshold = M+11+d
                assert threshold < 10+2*k
                for raw in range(threshold+5, threshold+11):
                    assert M+11+d < 10+min(raw+1, 2*k)
                    seq = list(range(2*k+1))
                    costs = []
                    for h in range(2*k+2):
                        data = [0]*(2*h)+seq
                        costs.append(shift+h+20+data[2*k])
                    assert min(costs+[raw+1]) == d
                    assert [i for i, c in enumerate(costs) if c == d] == [k]
                    short = ["old"]*(shift-1+k)+["front"]+["old"]*20
                    long = ["old"]+short
                    assert next(i for i, (u,v) in enumerate(zip(short,long),1)
                                if u != v) == shift+k
                    runs += 1
    return runs


def slow(n):
    # A normal pair of generators suffices for the actual prefix test.
    f = lam("b", b)
    g = lam("s x", s)
    form = lam("p q a", app(p, p, q, a, zero, app(a, x), app(q, p, q, a, zero)))
    code = lam("i x", app(i, form, f, g))
    copies = [I]*n
    half = lam(" ".join(["u"+str(k) for k in range(n)]+["r q t"]),
               app(q, I, app(r, *copies, r, q, t)))
    w = lam("w", app(var("w"), var("w")))
    tag = app(w, w)
    root = app(half, *copies, half, code, tag)
    assert step(tag) is tag and half.normal and code.normal and not root.free
    cur = root
    arities = []
    while cur.op == "app":
        arities.append(beta["arity"](cur))
        cur = step(cur)
    assert cur is layer(root, f, g)
    assert arities[0] == n+3 and max(arities[1:]) < n+3
    # A spine is clear or stops at one of n+1 positions, encoded 0 to n.
    # An inherited operator box prevents even the first dummy step.
    states = [0, 0, 0, 0, 0]
    for initial in range(-1, n+1):
        for left in range(-1, n+1):
            for right in range(-1, n+1):
                for bits in range(32):
                    operand = bits & 1
                    stop = initial
                    seen = set()
                    generation = 0
                    while stop < 0:
                        state = (min(generation, 1), bool(operand))
                        if state in seen:
                            generation = 4
                            break
                        seen.add(state)
                        shift = 3 if generation else 1
                        stop = right if generation else left
                        if operand or (bits >> shift) & 1:
                            stop = 0
                        operand |= (bits >> (shift+1)) & 1
                        generation += 1
                        assert generation <= 3
                    states[generation] += 1
    assert all(states)
    return [arities, states]


LEAN = r"""import FrontierResearch.Directed.Delay

namespace Spread
open FrontierResearch Directed.Budget
abbrev Ctx := T Unit
abbrev Term := T Empty

def insert (b : Ctx) (x : Term) := sub (fun _ => x) b

def stack : List Ctx → Term → Term
  | [], x => x
  | b :: bs, x => insert b (stack bs x)

inductive Chain : Ctx → Ctx → List Ctx → Prop where
  | last {b c} (p : Par b c) : Chain b c []
  | cons {b m c bs} (p : Par b m) (q : Chain m c bs) : Chain b c (m :: bs)

variable {b c : Ctx} {bs : List Ctx} {x y : Term}

theorem slide (s : Chain b c bs) (p : Par x y) :
    Par (insert b (stack bs x)) (stack bs (insert c y)) := by
  induction s with
  | last h => exact h.subst (s := fun _ => x) (t := fun _ => y) (fun _ => p)
  | @cons a m c us h _ ih =>
    exact h.subst (s := fun _ => insert m (stack us x))
      (t := fun _ => stack us (insert c y)) (fun _ => ih)

theorem transport (bs : List Ctx) (p : Red x y) :
    Red (stack bs x) (stack bs y) := by
  induction bs with
  | nil => exact p
  | cons a _ ih =>
    exact Red.map (f := insert a) (fun {u v} h =>
      (Par.refl a).subst (s := fun _ => u) (t := fun _ => v) (fun _ => h)) ih

theorem price (s : Chain b c bs) (p : Par x y) (q : Red x (insert c y)) :
    Compare 1 (insert b (stack bs x)) (stack bs x) :=
  ⟨_,.more (slide s p) .done,transport bs q⟩

#print axioms slide
#print axioms price
end Spread

namespace Slow
open FrontierResearch T Factor Directed.Budget Directed.Delay
local infixl:70 " ·ₗ " => T.app

def worker (n : Nat) : Closed :=
  lam (lam (lam
    (var (some none) ·ₗ I ·ₗ
      (call n (var (some (some none))) (var (some none)) ·ₗ var none))))

def gate (n : Nat) (q t : Closed) := call n (suspend n (worker n)) q ·ₗ t

theorem ready (n : Nat) : normal (worker n) = true := by
  obtain ⟨a,b⟩ := neutral n (var (some (some (none : Option Empty)))) rfl rfl
  simp only [worker,call,normal,a,b]
  rfl

theorem pass {A B : Type} (m : T A) (s : A → T B) :
    sub (up s) (ren some m) = ren some (sub s m) := by
  rw [subRen,renSub]
  rfl

theorem restartTag (n : Nat) (q t : Closed) :
    Red (worker n ·ₗ suspend n (worker n) ·ₗ q ·ₗ t) (q ·ₗ I ·ₗ gate n q t) := by
  apply Red.trans (Red.app (Red.app Generator.fire .refl) .refl)
  simp only [call,sub,up,plug,subChain]
  apply Red.trans (Red.app Generator.fire .refl)
  simp only [sub,up,plug,subChain,cancel,pass]
  apply Red.trans Generator.fire
  simp only [sub,plug,subChain,cancel,gate,call]
  exact .refl

variable {m d q t u : Closed}
theorem budget (n : Nat) (a : normal m = true) (b : normal d = true) (c : normal q = true)
    (p : Rounds n (chain n (suspend n m) ·ₗ d ·ₗ q ·ₗ t) u) :
    ∃ v, Red t v ∧ Red u (m ·ₗ d ·ₗ q ·ₗ v) := by
  induction n generalizing t u with
  | zero =>
    cases p
    exact ⟨_,.refl,.refl⟩
  | succ n ih =>
    rw [chain,suspend] at p
    have h := (((tick (suspendNormal n a)).spine n).arg b).arg c
    cases p with
    | more r s =>
      cases r with
      | app l r =>
        rcases h.2 _ l with w|w
        · rw [w] at s
          have drop : Red (lam (ren some (suspend n m)) ·ₗ I) (suspend n m) := by
            apply Red.trans Generator.fire
            rw [cancel]
            exact .refl
          obtain ⟨v,rv,sv⟩ := rectangle s
            (.app (.app (.app (chainRed n drop) .refl) .refl) .refl)
          obtain ⟨z,hz,zz⟩ := ih rv
          exact ⟨z,.step r hz,sv.trans zz⟩
        · rw [w] at s
          obtain ⟨z,hz,zz⟩ := ih s
          exact ⟨z,.step r hz,zz⟩

theorem overtake (n : Nat) (a : normal q = true) (p : Rounds n (gate n q t) u) :
    ∃ v, Red t v ∧ Red u (q ·ₗ I ·ₗ gate n q v) := by
  obtain ⟨v,r,s⟩ := budget n (ready n) (suspendNormal n (ready n)) a p
  exact ⟨v,r,s.trans (restartTag n q v)⟩

#print axioms overtake
end Slow
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(dict(fields=["k", "extra", "chain", "read"],
                              trials=[trial(*pr) for pr in ((0, 0), (1, 1), (2, 4),
                                                           (4, 10), (7, 18), (12, 25))],
                              checks=depths(),
                              slow={n: slow(n) for n in (4, 7, 12)}), indent=2))
