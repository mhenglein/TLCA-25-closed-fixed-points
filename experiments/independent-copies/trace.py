"""Check visible and stored field origins on (2). Python 3.12, or --stdin."""
from collections import Counter
from itertools import count
import json
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parents[2]

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print("""import FrontierResearch.Injective

namespace FrontierResearch.Copies
open T Factor Injective
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
abbrev Rel := Closed → Closed → Prop
inductive Eqv (R : Rel) : Rel where
  | beta {x y} : Beta x y → Eqv R x y
  | ax {x y} : R x y → Eqv R x y
  | symm {x y} : Eqv R x y → Eqv R y x
  | trans {x y z} : Eqv R x y → Eqv R y z → Eqv R x z
  | ctx {x y} (c : Closed) : Eqv R x y → Eqv R (c ·ₗ x) (c ·ₗ y)

variable {D : Nat → Closed → Prop} {R : Rel} {F x y : Closed} {n : Nat}
def Same (D : Nat → Closed → Prop) (n : Nat) (x y : Closed) :=
  ∀ c : Closed, ∀ k ≤ n, D k (c ·ₗ x) ↔ D k (c ·ₗ y)

def compose (c a : Closed) : Closed :=
  lam (ren some c ·ₗ (ren some a ·ₗ var none))
theorem comp (c a x : Closed) :
    Beta (compose c a ·ₗ x) (c ·ₗ (a ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact .refl

def Stable (D : Nat → Closed → Prop) := ∀ k, ∀ {a b}, Beta a b → (D k a ↔ D k b)

theorem close (h : Stable D) (seeds : ∀ a b, R a b → Same D n a b)
    (q : Eqv R x y) : Same D n x y := by
  induction q with
  | beta u => exact fun _ k _ => h k (.app .refl u)
  | ax u => exact seeds _ _ u
  | symm _ ih => exact fun c k l => (ih c k l).symm
  | trans _ _ ih jh => exact fun c k l => (ih c k l).trans (jh c k l)
  | ctx a _ ih =>
    intro c k l
    exact (h k (comp c a _)).symm.trans ((ih (compose c a) k l).trans (h k (comp c a _)))

inductive Guard (F : Closed) (R : Rel) : Rel where
  | intro {a b} : Eqv R a b → Guard F R (F ·ₗ a) (F ·ₗ b)

theorem sound (h : Stable D) (z : ∀ a, D 0 a)
    (step : ∀ m a b, (∀ k ≤ m, D k a ↔ D k b) →
      Same D (m+1) (F ·ₗ a) (F ·ₗ b))
    (progress : ∀ a b, R a b → Eqv (Guard F R) a b) :
    ∀ m a b, Eqv R a b → Same D m a b := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ c k l
    obtain rfl := Nat.eq_zero_of_le_zero l
    exact iff_of_true (z _) (z _)
  | succ m ih =>
    intro a b e
    refine close h ?_ e
    intro p q r
    refine close h ?_ (progress p q r)
    intro u v g
    cases g with
    | @intro s t p =>
      apply step
      intro k l
      exact (h k (Beta.root (m := var none) (n := s))).symm.trans
        ((ih s t p I k l).trans (h k (Beta.root (m := var none) (n := t))))
#print axioms sound
end FrontierResearch.Copies""")
    raise SystemExit

m = runpy.run_path(str(root / "experiments/masked-returns/trace.py"))
label, at, plain, depth, app, lam, I, K, omega, need, lift, probe = (
    m[k] for k in "label at plain depth app lam I K omega need lift probe".split())
cut = m["cut"]
origins, places = m["path_origins"], m["positions"]
pair = runpy.run_path(str(root / "experiments/history-actions/trace.py"))["pair"]
fst, snd = K, lam(2, 0)
left, right = (0, 0, 1), (0, 1)
slot = (0, 0, 1, 1)
o = lam(4, 3)
stats = Counter()


def fire(t, path):
    # Verify at the redex, retaining all original binder words in the tree.
    s = at(t, path)
    u = cut["contract"](t, path)
    need(plain(at(u, path)) == probe["one"](plain(s), ()), "wrong step")
    stats["contractions"] += 1
    return u


def head(t, prefix, steps):
    for _ in range(steps):
        p = prefix
        while not probe["redex"](plain(at(t, p))):
            need(len(at(t, p)[1]) == 2, "missing head step")
            p += (0,)
        t = fire(t, p)
    return t


def gen(side, front):
    # Scott indices and the protected application, with short test outputs.
    n = 5 if front else 3
    f, g, i = n-1, n-2, n-3
    nxt = lam(4, app(1, i+4, I, (fst, snd)[side], I))
    code = app(i, I, I, lam(4, I), I, (K if front else I))
    tail = app(g, f, g, nxt)
    if front:
        body = app(f, f, g, i, app(n, code), app(f, f, g, nxt, 1, tail, 0))
    else:
        body = app(f, f, g, nxt, app(n, code), tail, app(g, f, g, i))
    out = lam(n, body)
    need(not any(probe["redex"](u) for _, u in probe["walk"](out)), "not normal")
    return out


gens = [(gen(i, True), gen(i, False)) for i in range(2)]


def field(i, x, share=False):
    f, g = gens[i]
    if share:
        return lam(1, app(lam(2, app(1, 1, 0, o, app(2, lift(x, 3)),
                                     app(0, 1, 0, o))), f, g))
    return lam(1, app(f, f, g, o, app(0, lift(x, 1)), app(g, f, g, o)))


def B(x, share=False):
    return pair(field(0, x, share), field(1, x, share))


def data(tag, share=False):
    d = lam(1, pair(field(0, 0, share), I))
    e = pair(field(0, tag, share), I)

    def push(w):
        return pair(e, w)

    g = lam(1, push(app(0, 0)))
    z = app(g, g)
    r = lam(2, app(0, snd, fst, snd, B(app(1, 1, push(0)), share)))
    k = push(pair(app(0, tag), z))
    a = app(r, r, k)
    src = app(lam(1, pair(app(0, a, fst), field(1, a, share))), d)

    def T(j):
        w = push(push(z))
        for _ in range(j):
            w = push(w)
        return app(r, r, w)
    return src, T


def release(w):
    # Both administrative steps, innermost first, also under binders.
    ps = [p for p, u in probe["walk"](plain(w))
          if probe["redex"](u) and u[1] in (gens[0][0], gens[1][0])]
    for p in sorted(ps, key=len, reverse=True):
        need(p[-1] == 0, "missing second share argument")
        w = fire(fire(w, p), p[:-1])
    return w


def check(tag):
    src = data(tag, True)[0]
    short, T = data(tag)
    s = label(src, count())
    w = release(s)
    need(plain(w) == short, "release")
    # Expose the outer pair and reduce the two hidden calls.
    w = fire(w, ())
    w = head(w, left, 4)
    for side in (left, right):
        w = fire(w, side + slot + (1,) + right + left)
    need(plain(w) == B(T(0)), "B[T0]")

    x = y = w
    for side in (left, right):
        p = side + slot
        x = head(x, p, 12)  # two R steps, three projections and one I
        y = fire(y, p + (1,) + right*2)
    need(plain(x) == B(B(T(1))) and plain(y) == B(T(1)), "comparison")

    # Check the two readings and follow one extra forced read of W1.
    demanded = set()
    relevant = set()
    visible = at(y, left)[0][-1]
    for side in (left, right):
        p = side + slot
        q = p + (1,) + right + left + left
        need(plain(at(y, q)) == field(0, tag), "right target")
        need(at(y, q)[0][-1] == visible, "right binder not shared")
        relevant.update(origins(y, q))
        for more in (left, right):
            a = at(x, p + more + slot + (1,) + right + left + left)
            need(plain(a) == field(0, tag) and a[0][-1] != visible, "left target")
            stats["independent_copies"] += 1
        z = head(y, p, 12)
        need(plain(at(z, p)) == B(T(2)), "read")
        demanded.update(origins(z, p))
        stats["shared_copies"] += 1
    demanded.update(origins(y, left))
    need(relevant <= demanded, ("missing ancestors", sorted(relevant - demanded)))
    stats["source_nodes"] += sum(1 for _ in places(s))
    stats["tested_covering_origins"] += len(relevant)
    stats["comparisons"] += 1


if __name__ == "__main__":
    for t in (I, K, omega, app(I, omega)):
        check(t)
    print(json.dumps(stats, sort_keys=True, indent=2))
