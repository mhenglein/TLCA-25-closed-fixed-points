"""Focused de Bruijn controls for both masked registers. Python 3.12."""
import json
from pathlib import Path
from runpy import run_path
import sys


LEAN = r"""import Std

namespace Damage

-- At level l the stored slots collectively permit s l n at threshold n.
-- f l n asserts that the continuation at l passes n levels.
theorem scan (s f : Nat → Nat → Prop) (zero : ∀ l, f l 0)
    (next : ∀ l n, f l (n+1) ↔ s l n ∧ f (l+1) n) (l n : Nat) :
    f l n ↔ ∀ i, i < n → s (l+i) (n-i-1) := by
  induction n generalizing l with
  | zero => exact iff_of_true (zero l) (by intro i h; omega)
  | succ n ih =>
    rw [next, ih]
    constructor
    · rintro ⟨h,g⟩ (_ | i) hi
      · simpa using h
      · simpa [show l+i.succ = l+1+i by omega,
               show n+1-i.succ-1 = n-i-1 by omega] using g i (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro i hi
      simpa [show l+i.succ = l+1+i by omega,
             show n+1-i.succ-1 = n-i-1 by omega] using h i.succ (by omega)

theorem stationary (j d n : Nat) :
    (∀ l, l < n → (j < l → n-l-1 ≤ d)) ↔ n ≤ j+2+d := by
  constructor
  · intro h
    by_cases h' : j+1 < n
    · have := h (j+1) h' (by omega)
      omega
    · omega
  · intros
    omega

theorem growing (k u d n : Nat) (hu : 1 < u) :
    (∀ l, l < n → (k < l → n-l-1 ≤ u*k-u*(l-k-1)+d)) ↔ n ≤ 2*k+2+d := by
  constructor
  · intro h
    by_cases ht : 2*k+1 < n
    · have h' := h (2*k+1) ht (by omega)
      rw [show 2*k+1-k-1=k by omega, Nat.sub_self] at h'
      omega
    · omega
  · intro h l _ hkl
    have low : k-(l-k-1) ≤ u*k-u*(l-k-1) := by
      rw [← Nat.mul_sub]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

#print axioms scan
#print axioms stationary
#print axioms growing
end Damage
"""

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print(LEAN, end="")
    raise SystemExit

src = run_path(str(Path(__file__).resolve().parents[1] / "earlier-releases/trace.py"))
(app, lam, pair, pushes, lift, I, K, E, Q, gate, anchor, tail, stage, field, eq,
 succ, head, reach, normal, at, slot, child, reg, rest, need) = (
    src[k] for k in ("app lam pair pushes lift I K E Q gate anchor tail stage field eq "
                     "succ head reach normal at slot child reg rest need").split()
)
delta = lam(1, app(0, 0))
omega = app(delta, delta)
repeat = lam(2, pair(0, app(1, 1, 0)))


def small_table(active, cell):
    """Front reads one cell at one address. Other branches return S."""
    def controller(p, q):
        a = anchor(lift(p, 3), lift(q, 3))
        no = lam(1, app(0, I, src["const_i"], a, a, I))
        yes = lam(1, app(2, *([E]*cell), K))
        return lam(2, app(eq(0, active+1), yes, no, 0))

    # p and q beneath the six f binders and the two R binders.
    z = app(0, repeat, repeat, app(0, Q, gate(7, 6)))
    link = lam(2, app(0, controller(7, 6), z, 1))
    raw = app(2, I, src["const_i"], link, 2, I)
    nxt = app(5, 5, 4, 3, succ(2), 1, tail(5, 4, 3, succ(2)))
    f = lam(6, stage(5, 4, 3, 2, raw, app(nxt, 0)))
    _, g = src["generator"](-1, 5, False)
    return f, g, controller(f, g)


def templates(f, g, m):
    t = succ(1)
    base = lam(3, stage(f, g, 2, t, 0, tail(f, g, 2, t)))

    def update(r, y):
        nxt = app(lift(r, 3), 2, succ(1), 0)
        value = app(m, lift(y, 3), t)
        return lam(3, stage(f, g, 2, t, value, app(nxt, tail(f, g, 2, t))))

    return base, update


def count_p(t, p):
    if t == p:
        return 1
    return 0 if isinstance(t, int) else sum(count_p(a, p) for a in t)


def exposed(x, level, heads):
    """Take only the chosen split, keeping even a divergent register entry."""
    field_term = head(x, (), heads)
    for i in range(level+1):
        field_term = head(field_term, (0,) + child*i, 3)
    slots = [at(field_term, (0,) + child*j + slot) for j in range(level+1)]
    return field_term, slots


def stationary(address, cell):
    f, g, m = small_table(address, cell)
    p = app(Q, gate(f, g))
    a = anchor(f, g)
    s = app(a, a, I)
    need(all(normal(x) for x in (f, g, gate(f, g))), "normal halves")
    need(src["open_gate"](p, ()) == field(f, g, p), "P at one field")
    z = app(repeat, repeat, p)
    base, update = templates(f, g, m)
    loop = lam(4, app(2, 0, K, app(3, 3, update(2, 1), 1)))

    def start(w):
        return app(loop, loop, base, w)

    # Compare the same old argument by both paths.
    left = head(base, reg, 6)
    pos = reg+slot
    left = head(left, pos, 7)
    for site in ((0, 1), (0, 1, 1)):
        left = head(left, pos+site, 1)
    right = head(update(base, z), reg+child, 3)
    need(left == right, "stationary stage comparison")
    root, _ = exposed(start(z), 0, 3)
    joined = app(loop, loop, left, z)
    need(head(root, (0,)+slot+(0, 1)+reg+child, 3) ==
         field(f, g, joined), "stationary continuation")

    checks = []
    for index in range(cell+2):
        unfolded = start(z)
        for r in range(index+1):
            unfolded = head(unfolded, (1,)+rest*r, 2)
        need(unfolded == start(pushes(p, index+1, z)), "common ancestor")
        x = start(pushes(p, index, pair(omega, z)))
        observed = []
        for l in range(address+3):
            _, slots = exposed(x, l, 3)
            for j, entry in enumerate(slots[:-1]):
                if j == address:
                    target = omega if index == cell else p
                else:
                    target = s
                reach(entry, (), target)
                if target == omega:
                    observed.append(l+1)
            x = slots[-1]
        need(observed == ([address+2, address+3] if index == cell else []),
             "first missing entry")
        checks.append(observed)
    return dict(address=address, read=cell, missing=checks)


def growing(k, u):
    f, g = src["generator"](k, u, False)
    p = app(Q, gate(f, g))
    base, update = templates(f, g, src["controller"](f, g, k, u))
    a = anchor(f, g)
    s = app(a, a, I)
    op = lam(1, field(f, g, 0))
    # The only v in either half is the register entry, outside 5 binders.
    rec = app(4, 4, update(3, 2), pushes(5, u, 2), 1)
    half = lam(5, app(3, 0, K, rec))
    stream = app(src["Z"], src["Z"], op, 0)
    tag = lam(3, app(2, 1, 0, I))
    ctx = lam(1, app(half, half, base, stream, tag))
    need(count_p(app(ctx, p), p) == 1, "single original P")

    def direct(q):
        x = head(app(ctx, q), (), 1)
        seen = []
        for l in range(2*k+3):
            _, slots = exposed(x, l, 4)
            for j, entry in enumerate(slots[:-1]):
                if j != k:
                    reach(entry, (), s)
                    continue
                target = q
                cost = max(u*k-u*(l-j-1), 0)
                for _ in range(cost):
                    target = app(op, target)
                reach(entry, (), target)
                seen.append(l+1+cost)
            x = slots[-1]
        need(min(seen) == 2*k+2, "minimum in the direct slots")
        return seen

    original = direct(p)
    need(direct(omega) == original, "single source changes every selected entry")
    return dict(k=k, u=u, seen=original)


if __name__ == "__main__":
    print(json.dumps(dict(stationary=[stationary(0, 1), stationary(2, 0)],
                          growing=growing(1, 5), beta=src["counts"]["beta"])))
