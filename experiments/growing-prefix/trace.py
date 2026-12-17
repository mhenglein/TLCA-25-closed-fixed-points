"""Clock labels under full beta steps, list links and erasure controls."""
from functools import cache
import json
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs/trace.py"))
var, lam, app, sub, step, at, get, I = (
    beta[k] for k in "var lam app sub step at get I".split())
sys.setrecursionlimit(6000)
p, q, c, b, t, w, v, r, k, d, z, m, n, h, i, a = map(var, "p q c b t w v r k d z m n h i a".split())
K = lam("j l", var("j"))
E = lam("j l", var("l"))
delta = lam("l", app(var("l"), var("l")))
omega = app(delta, delta)
R = lam("r k q d", app(d, I, app(r, r, k, app(q, E))))


def cell(u):
    return lam("d", app(d, I, u))


def prefix(u, count):
    for _ in range(count):
        u = cell(u)
    return u


def until(u, target, bound=250):
    for _ in range(bound+1):
        if u is target:
            return u
        u = step(u)
    raise AssertionError("head limit")


@cache
def successors(u):
    if u.op == "var":
        return frozenset()
    if u.op == "lam":
        return frozenset(lam(u.x, r) for r in successors(u.y))
    out = {app(v, u.y) for v in successors(u.x)}
    out.update(app(u.x, v) for v in successors(u.y))
    if u.x.op == "lam":
        out.add(sub(u.x.y, u.x.x, u.y))
    return frozenset(out)


def reach(u, limit):
    found = {u}
    fringe = {u}
    for _ in range(limit):
        fringe = {next_u for cur in fringe for next_u in successors(cur)} - found
        found.update(fringe)
    return found


def clocks(depth):
    tags = [I, K, app(I, omega)]
    operators = {}
    labels = [var("tail%d" % j) for j in range(len(tags))]
    for j, tag in enumerate(tags):
        for op in reach(app(R, R, tag), depth):
            assert op not in operators
            operators[op] = j
    calls = [app(R, R, tag, z) for tag in tags]
    used = set()

    @cache
    def lift(u):
        if "z" not in u.free:
            return u
        if u.op == "lam":
            return lam(u.x, lift(u.y))
        assert u.op == "app"
        if u.x in operators:
            cur, age = u.y, 0
            while cur is not z:
                assert cur.op == "app" and cur.y is E
                cur = cur.x
                age += 1
            assert age <= depth
            used.add((operators[u.x], age))
            return prefix(labels[operators[u.x]], depth-age)
        return app(lift(u.x), lift(u.y))

    # Pending operators compared against independent searches on R R tag.
    for j, root in enumerate(calls):
        for cur in reach(root, depth):
            assert lift(cur) is prefix(labels[j], depth)
    xy = lam("f", app(var("f"), var("f")))
    erase = lam("f", calls[1])
    contexts = [app(xy, calls[0]), app(erase, calls[2]), app(calls[1], calls[0]),
                app(calls[0], K), app(E, calls[1], calls[2])]
    total = replayed = 0
    for start in contexts:
        for cur in reach(start, depth-1):
            before = lift(cur)
            for nxt in successors(cur):
                after = lift(nxt)
                total += 1
                if after is not before:
                    assert after in successors(before)
                    replayed += 1
    return dict(depth=depth, operators=len(operators), max_age=max(v for _, v in used),
                contexts=len(contexts), edges=total, exterior=replayed)


def tests(limit):
    zero = lam("h", app(h, I))

    def succ(u):
        return lam("h", app(u, h, I))

    def B(P, Q, local, state, addr):
        return app(Q, P, Q, local, state, addr)

    def stage(P, Q, state, addr, child, tail):
        return app(P, P, Q, c, state, addr, app(c, child), tail)

    def field(P, Q, state, child):
        return lam("c", stage(P, Q, state, zero, child, B(P, Q, c, state, zero)))

    D = lam("d p q i b", field(p, q, b, app(d, d, p, q, i, app(b, E))))
    J = lam("r m d", app(d, lam("w", app(r, r, app(m, E))), m))
    N = app(t, app(t, I, J, J, app(b, E)), E)
    V = app(t, I, D, D, p, q, I, app(b, E))
    U = app(t, I, D, D, p, q, K, N)
    st = succ(t)
    child = app(p, p, q, c, b, st, w, B(p, q, c, b, st))
    f = lam("p q c b t w v", stage(p, q, b, t, V, app(child, v)))
    g = lam("p q c b t", app(stage(p, q, b, st, U, B(p, q, c, b, st)), B(p, q, c, b, t)))
    half = lam("r p q n h a", app(a, app(r, r, p, q, cell(n), field(p, q, cell(n), h))))
    assert all(u.normal and not u.free for u in (D, J, f, g, half))

    def G(tag, state):
        return app(D, D, f, g, tag, state)

    for tag in (I, K):
        arg = cell(z)
        inner = until(G(tag, arg), field(f, g, arg, G(tag, app(arg, E))))
        inner = at(inner, "dlrrr", lambda u: until(u, z))
        assert inner is field(f, g, arg, G(tag, z))
        start = app(half, half, f, g, z, G(tag, z))
        end = lam("a", app(a, app(half, half, f, g, arg, inner)))
        until(start, end)

    addr = zero
    for j in range(limit+1):
        def install(u):
            return sub(sub(sub(sub(u, "p", f), "q", g), "b", z), "t", addr)
        front, back = install(V), install(U)
        until(front, G(I, app(z, E)))
        left = stage(f, g, z, addr, back, B(f, g, c, z, addr))
        right = stage(f, g, z, addr, front, B(f, g, c, z, addr))
        for _ in range(7):
            left = step(left)
        for _ in range(5):
            right = at(right, "r", step)
        assert left is right
        raw = until(back, G(K, install(N)))
        tail = app(z, *([E]*(j+2)))
        assert at(raw, "r", lambda u: until(u, tail, 500)) is G(K, tail)
        addr = succ(addr)
    return dict(links=limit+1, outer=2, normal=True)


def levels(limit):
    J = lam("r w t", app(w, app(t, app(r, r))))
    marker = lam("d", app(d, lam("r", I), z))
    reader = lam("h t", I)
    enabled = blocked = 0
    for age in range(limit+1):
        state = prefix(z, age)
        until(app(prefix(marker, age), app(J, J)), I, 12*age+20)
        until(app(state, app(J, J)), app(z, app(J, J)), 12*age+20)
        for j in range(1, limit+2):
            gate = app(state, *([E]*(j-1)), reader)
            if age >= j:
                until(gate, I)
                enabled += 1
            else:
                until(gate, app(z, *([E]*(j-1-age)), reader))
                blocked += 1
    return dict(maximum=limit, enabled=enabled, blocked=blocked)


LEAN = r"""import FrontierResearch.WeakHead
import FrontierResearch.Factor
namespace Prefix
open FrontierResearch T WeakHead Factor
variable {A : Type} {u v : T A}
local infixl:70 " ∙ " => T.app

def E : T A := lam (lam (var none))
def cell (x : T A) := lam ((var none ∙ I) ∙ ren some x)
def R : T A :=
  let r : T (Option (Option (Option (Option A)))) := var (some (some (some none)))
  let k := var (some (some (none : Option (Option A))))
  let q := var (some (none : Option (Option (Option A))))
  lam (lam (lam (lam ((var none ∙ I) ∙ (r ∙ r ∙ k ∙ (q ∙ E))))))

def call (k z : T A) := R ∙ R ∙ k ∙ z

theorem openCall (k z : T A) : Path (call k z) (cell (call k (z ∙ E))) := by
  apply Path.step (.left (.left .root))
  apply Path.step (.left .root)
  apply Path.step .root
  simp only [R,E,I,call,cell,sub,plug,ren,up,Option.map,subRen,renRen]
  rw [show sub (fun x => var (some x)) k = ren some k from
      (renSub k var some).symm.trans (by rw [subId])]
  exact .refl

theorem takeTail (x : T A) : Red (cell x ∙ E) x := by
  apply Red.step (Par.root (Par.refl _) (Par.refl _))
  simp only [sub,plug,cancel]
  apply Red.step (Par.app (Par.root (Par.refl _) (Par.refl _)) (Par.refl _))
  apply Red.step (Par.root (Par.refl _) (Par.refl _))
  exact .refl

def stuck (l r t : T A) := ∃ p q, t = p ∙ q ∧ Red l p ∧ Red r q

theorem step {l r t : T A} (a : Head (l ∙ r) u) (p : Red (l ∙ r) t) :
    stuck l r t ∨ Red u t := by
  obtain ⟨_,h,k⟩ := factor p
  cases h with
  | refl =>
    cases k with
    | app x y => exact .inl ⟨_,_,rfl,x.red,y⟩
  | step b q =>
    cases a.det b
    exact .inr (q.red.trans k.red)

theorem back {l r t : T A} (a : Head l u) (p : stuck u r t) : stuck l r t := by
  obtain ⟨_,_,e,x,y⟩ := p
  exact ⟨_,_,e,.step a.par x,y⟩

theorem view {k z t : T A} (h : Red (call k z) t) :
    stuck (R ∙ R ∙ k) z t ∨ Red (cell (call k (z ∙ E))) t := by
  rcases step (.left (.left .root)) h with e | p
  · exact .inl e
  rcases step (.left .root) p with e | p
  · exact .inl (back (.left .root) e)
  rcases step .root p with e | p
  · exact .inl (back (.left .root) (back .root e))
  right
  simp only [R,E,I,call,cell,sub,plug,ren,up,Option.map,subRen,renRen] at p ⊢
  rw [show sub (fun x => var (some x)) k = ren some k from
      (renSub k var some).symm.trans (by rw [subId])] at p
  exact p
#print axioms view
#print axioms openCall
#print axioms takeTail
end Prefix
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(dict(clocks=clocks(8), periodic=tests(14), levels=levels(30)), indent=2))
