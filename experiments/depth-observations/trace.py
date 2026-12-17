"""Applied generator blocks and a finite selector model, or --stdin for Lean."""
from collections import Counter
from itertools import count, product
import json
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parents[2]

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print("""import FrontierResearch.Injective

namespace FrontierResearch.HistoryKernel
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


inductive Links (R E : Rel) : Rel where
  | base {x y} : Eqv R x y → Links R E x y
  | edge {x y} : E x y → Links R E x y
  | symm {x y} : Links R E x y → Links R E y x
  | trans {x y z} : Links R E x y → Links R E y z → Links R E x z

variable {R E : Rel} {J x y : Closed}
def compose (c a : Closed) : Closed :=
  lam (ren some c ·ₗ (ren some a ·ₗ var none))
theorem comp (c a x : Closed) :
    Beta (compose c a ·ₗ x) (c ·ₗ (a ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact .refl


def Respects (D : Closed → Prop) (R : Rel) :=
  ∀ a b, R a b → ∀ c : Closed, D (c ·ₗ a) ↔ D (c ·ₗ b)

theorem close {D : Closed → Prop} (h : ∀ {a b}, Beta a b → (D a ↔ D b))
    (seed : Respects D R) (q : Eqv R x y) : D x ↔ D y := by
  have e : ∀ c : Closed, D (c ·ₗ x) ↔ D (c ·ₗ y) := by
    induction q with
    | beta u => exact fun _ => h (.app .refl u)
    | ax u => exact seed _ _ u
    | symm _ ih => exact fun c => (ih c).symm
    | trans _ _ ih jh => exact fun c => (ih c).trans (jh c)
    | ctx a _ ih =>
      intro c
      exact (h (comp c a _)).symm.trans ((ih (compose c a)).trans (h (comp c a _)))
  exact (h (Beta.root (m := var none) (n := x))).symm.trans
    ((e I).trans (h (Beta.root (m := var none) (n := y))))

def Scores (R E : Rel) (J : Closed) :=
  ∀ (w : Closed → Int), (∀ a b, Eqv R a b → w a = w b) →
    (∀ a b, E a b → w a = w b) →
    ∃ D : Int → Closed → Prop, (∀ k, Respects (D k) R) ∧
      (∀ k, ∀ {a b}, Beta a b → (D k a ↔ D k b)) ∧
      (∀ k a, D k (J ·ₗ a) ↔ k = w a)

theorem kernel (score : Scores R E J)
    (printed : ∀ a b, E a b → Eqv R (J ·ₗ a) (J ·ₗ b)) :
    Eqv R (J ·ₗ x) (J ·ₗ y) ↔ Links R E x y := by
  classical
  constructor
  · intro q
    let w := fun a => if Links R E x a then (1 : Int) else 0
    have same : ∀ a b, Links R E a b → w a = w b := by
      intro a b g
      have u : Links R E x a ↔ Links R E x b :=
        ⟨fun d => .trans d g, fun d => .trans d (.symm g)⟩
      simp only [w,u]
    obtain ⟨D,r,h,d⟩ := score w (fun a b g => same a b (.base g))
      (fun a b g => same a b (.edge g))
    have e := (d (w x) y).mp ((close (h _) (r _) q).mp ((d _ x).mpr rfl))
    have i : Links R E x x := .base (.beta .refl)
    apply Classical.byContradiction
    intro f
    simp [w,i,f] at e
  · intro p
    induction p with
    | base u => exact .ctx J u
    | edge u => exact printed _ _ u
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'

#print axioms kernel
end FrontierResearch.HistoryKernel""")
    raise SystemExit

cut = runpy.run_path(str(root / "experiments/labelled-cut/trace.py"))
hist = runpy.run_path(str(root / "experiments/history-actions/trace.py"))
app, lam, pair, succ, lift, need, I, K, omega = (
    hist[k] for k in "app lam pair succ lift need I K omega".split())
label, head, plain = (cut[k] for k in ("label", "head", "plain"))
zero = lam(2, 0)
stats = Counter()


def generator(front, threaded, receiver, loose):
    n = 3 + threaded + 2 * front
    f, g, t = n-1, n-2, n-3
    c = (n-4,) if threaded else ()
    tail = app(g, f, g, succ(t), *c)
    if loose:
        # The head copy uses every local binder in its print position.
        print_site = app(lift(receiver, n), *reversed(range(n)))
    else:
        data = app(t, I, I, K, I)
        print_site = app(lift(receiver, n), pair(*c, data) if c else data)
    if front:
        child = app(f, f, g, succ(t), *c, 1, tail)
        body = app(f, f, g, t, *c, print_site, app(child, 0))
    else:
        body = app(f, f, g, succ(t), *c, print_site, tail, app(g, f, g, t, *c))
    return lam(n, body)


def block(front, thread, receiver, loose):
    c = () if thread is None else (thread,)
    j = len(c)
    f, g = (generator(i, j, receiver, False) for i in [True, False])
    h = generator(front, j, receiver, loose)
    idx = app(I, zero)
    row = [f, g, idx, *c]
    tail = app(g, *row)
    if front:
        row.extend([app(receiver, omega), tail])
    new = succ(idx)
    final = app(g, f, g, new, *c)
    if loose:
        value = app(receiver, *row)
    else:
        data = app(idx, I, I, K, I)
        value = app(receiver, pair(*c, data) if c else data)
    child = app(f, f, g, new, *c, row[-2] if front else value, final)
    target = app(child, tail)
    if front:
        target = app(f, f, g, idx, *c, value, target)
    src = label(app(h, *row), count())
    for _ in row:
        src = head(src)
        stats["steps"] += 1
    need(plain(src) == target, "replayed exterior")
    stats["loose" if loose else "usual"] += 1


def selector(n, answer, options):
    # Symbolic codes for the links at and above the child levels.
    # A mismatch's signed score distinguishes it from every initial forest.
    # Retain u in both cases. Only the mismatch class is a default.
    row = []
    for i, u in enumerate(options):
        signed = tuple(int(i == k == answer) - int(k == i) for k in range(n))
        if min(signed) < 0:
            row.append(("K", i, u, answer))
        else:
            row.append(("J", u))
    stats["negative"] += sum(x[0] == "K" for x in row)
    # Independently explore ALL reverse front/back reductions after
    # using the late mismatch links. Empty rows have no initial label.
    pending, done, leaves = [tuple(row)], set(), set()
    while pending:
        w = pending.pop()
        if w in done:
            continue
        done.add(w)
        if len(w) == 1 or (w[0][0] != "K" and w[-1][0] != "K"):
            leaves.add(w)
            continue
        if w[0][0] == "K":
            pending.append(w[1:])
        if w[-1][0] == "K":
            pending.append(w[:-1])
    need(leaves == {(("J", options[answer]),)}, "inconsistent reverse path")
    stats["rows"] += 1
    stats["visited"] += len(done)


if __name__ == "__main__":
    for args in product((False, True), (None, K, omega), (0, I, K, omega), (False, True)):
        block(*args)
    for size in range(2, 7):
        for color in range(size):
            for choices in product(range(3), repeat=size):
                selector(size, color, choices)
    print(json.dumps(stats, sort_keys=True, indent=2))
