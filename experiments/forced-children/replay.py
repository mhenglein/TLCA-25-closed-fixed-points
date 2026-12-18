"""Check the tail construction by literal contractions and the group count by trees."""
import json
import sys
from itertools import product
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parents[1]
prefix = run_path(str(base / "nested-cuts/trace.py"))["LEAN"].split("def half")[0]
LEAN = "import FrontierResearch.Bohm\n" + prefix + r"""
open Bohm
theorem shift (s : A → T B) (m : T A) :
    sub (up s) (ren some m) = ren some (sub s m) := by
  rw [subRen,renSub]; rfl

def halfTail : T A :=
  let u : T (Option (Option (Option (Option A)))) := var (some (some (some none)))
  let q : T (Option (Option (Option (Option A)))) := var (some (some none))
  let k : T (Option (Option (Option (Option A)))) := var (some none)
  let v : T (Option (Option (Option (Option A)))) := var none
  lam (lam (lam (lam (q ·ₗ J ·ₗ I ·ₗ I ·ₗ I ·ₗ
    (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ k ·ₗ v ·ₗ (u ·ₗ u ·ₗ q))))))

def tail (F : Closed) : Closed := halfTail ·ₗ halfTail ·ₗ dataTerm (tested (compile F))

theorem decodeTail (F k v : Closed) :
    Red (tail F ·ₗ k ·ₗ v) (F ·ₗ k ·ₗ v ·ₗ tail F) := by
  let p := tested (compile F)
  let q : Closed := dataTerm p
  have de : Red (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I) F :=
    .trans (decodeRed p) (.trans (.app forceSKI (compileRed F)) fire)
  unfold tail
  apply Red.trans (Red.app (Red.app (Red.app fire .refl) .refl) .refl)
  simp only [sub, plug, up]
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  simp only [sub, ren, plug, up]
  apply Red.trans (Red.app fire .refl)
  simp only [sub, plug, up, cancel, shift]
  apply Red.trans fire
  simp only [sub, plug, cancel]
  exact .trans (.app (test p) (.app (.app (.app de .refl) .refl) .refl)) fire

-- E and P are arbitrary closed operators.
def widthBody (E P : Closed) : Closed :=
  let k : T (Option (Option (Option Empty))) := var (some (some none))
  let v : T (Option (Option (Option Empty))) := var (some none)
  let d : T (Option (Option (Option Empty))) := var none
  lam (lam (lam (closedIn E ·ₗ k ·ₗ (d ·ₗ (closedIn P ·ₗ v ·ₗ k) ·ₗ v))))

theorem openTail (E P k v : Closed) :
    let a := tail (widthBody E P)
    Red (a ·ₗ k ·ₗ v) (E ·ₗ k ·ₗ (a ·ₗ (P ·ₗ v ·ₗ k) ·ₗ v)) := by
  dsimp only
  apply Red.trans (decodeTail _ _ _)
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  simp only [widthBody, sub, up, plug, closedSub]
  apply Red.trans (Red.app fire .refl)
  simp only [sub, up, plug, shift, cancel, closedSub]
  apply Red.trans fire
  simp only [sub, plug, cancel, closedSub, closedSelf]
  exact .refl

#print axioms decodeTail
#print axioms openTail
end ReturnChecks
"""

if sys.argv[1:] == ["--stdin"]:
    print(LEAN, end="")
    sys.exit(0)
if sys.argv[1:] or not __debug__:
    raise SystemExit("run without parameters or with --stdin, assertions enabled")

syntax = run_path(str(base / "crossing-costs/trace.py"))
var, lam, app, sub, step, at, run, get, I, K = (
    syntax[k] for k in "var lam app sub step at run get I L".split())
p, q, a, t, w, u, y, h, d, k, v, x = map(var, "p q a t w u y h d k v0 x0".split())
off = app(lam("h", app(h, h)), lam("h", app(h, h)))
z = lam("h", app(h, I))
one = lam("h", app(h, I, I))


def end(b, front=p, back=q):
    return app(back, front, back, a, b)


def stage(b, val, rest, front=p, back=q):
    return app(front, front, back, a, b, app(a, val), rest)


# A closed instance with normal generators. Both prints reach S at a numeral.
half = lam("y p q a", stage(z, app(y, y, p, q), end(z)))
print_slot = app(t, I, half, half, p, q)
n = lam("h", app(t, h, I))
f = lam("p q a t w u", stage(
    t, print_slot, app(app(p, p, q, a, n, w, end(n)), u)))
g = lam("p q a t", app(stage(n, print_slot, end(n)), end(t)))
assert f.normal and g.normal and not (f.free | g.free)
default = app(half, half, f, g)
empty = end(z, f, g)
child = stage(one, default, end(one, f, g), f, g)
start = lam("a", empty)


def power(b, r):
    for _ in range(r):
        b = app(child, b)
    return b


def advance(b, r):
    return lam("a", power(app(b, a), r))


def worker(r):
    update = advance(k, r)
    return lam("d k v0 a", stage(
        z, app(d, d, update, v), app(k, a), f, g))


def check_reductions():
    assert run(default, [("", 3)]) is lam("a", stage(z, default, empty, f, g))
    # One back at level 0 activates the unnormalized numeral at the child.
    opened = run(empty, [("", 4)])
    assert opened.y is empty
    opened = run(opened, [("llrr", 3), ("lllrd", 1), ("lrrd", 1)])
    assert opened is app(child, empty)
    rows = 0
    for value, r in product((I, K, off, app(off, K)), (1, 2, 5, 11)):
        e = worker(r)
        state = start
        for i in range(9):
            following = advance(state, r)
            answer = run(app(e, e, state, value), [("", 3)])
            assert answer is lam("a", stage(
                z, app(e, e, following, value), app(state, a), f, g))
            tail = get(answer, "dr")
            for j in range(i + 1):
                tail = at(tail, "r" * (r*j), step)
            assert tail is power(empty, r*i)
            state = following
            rows += 1
    return rows


def nodes(tree):
    yield ()
    for i, y in enumerate(tree[1]):
        for name in nodes(y):
            yield (i,) + name


def insert(tree, name, is_front):
    payload, children = tree
    if not name:
        if is_front:
            return None, ((payload, ()),) + children
        return payload, children + ((None, ()),)
    i = name[0]
    at_child = insert(children[i], name[1:], is_front)
    return payload, children[:i] + (at_child,) + children[i+1:]


def labels(tree):
    payload, children = tree
    if payload is not None:
        yield payload
    for y in children:
        yield from labels(y)


def groups(tree):
    root, children = tree
    return ((root,) if root is not None else (),) + tuple(tuple(labels(y)) for y in children)


def wave(tree):
    root, children = tree
    return None, ((root, ()),) + tuple(wave(y) for y in children) + ((None, ()),)


def count_trees():
    a = (0, ((1, ((2, ()), (3, ()))), (4, ()), (5, ((6, ()),))))
    expected = groups(a)
    frontier = {a}
    checked = 0
    for _ in range(4):
        other = set()
        for tree in frontier:
            nxt = wave(tree)
            assert len(nxt[1]) == len(tree[1]) + 2
            assert list(labels(nxt)) == list(labels(tree))
            for name, side in product(nodes(tree), (0, 1)):
                y = insert(tree, name, side)
                assert tuple(t for t in groups(y) if t) == expected
                assert len(y[1]) == len(tree[1]) + (not name)
                other.add(y)
                checked += 1
        frontier = other
    return checked, len(frontier)


def profiles():
    # Explicit Church tails including both the zero and successor spellings.
    f0, x0 = var("f0"), var("x0")
    checked = 0
    for i in range(26):
        body = x0
        for _ in range(i):
            body = app(f0, body)
        y = lam("f0 x0", body)
        term = app(y, child, empty)
        assert run(term, [("", 2)]) is power(empty, i)
        s = lam("j f0 x0", app(f0, app(var("j"), f0, x0)))
        term = app(s, y, child, empty)
        assert run(term, [("", 3), ("r", 2)]) is power(empty, i+1)
        checked += 2
    return checked


moves, shapes = count_trees()
print(json.dumps(dict(openings=check_reductions(), tail_instances=profiles(),
                      moves=moves, final_trees=shapes), sort_keys=True))
