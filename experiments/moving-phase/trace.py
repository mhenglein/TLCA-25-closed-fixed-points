"""Finite controls for both cost directions, with no conversion oracle."""
from collections import Counter
from itertools import product, permutations
import json
from pathlib import Path
import runpy
import sys

base = runpy.run_path(str(Path(__file__).resolve().parents[1] / "fixed-endpoint/trace.py"))
app, lam, one, redex, I, K, omega, walk, lift, pair, normal, scott = (
    base[k] for k in "app lam one redex I K omega walk lift pair normal scott".split())
counts = Counter()


def need(ok, what):
    if not ok:
        raise AssertionError(what)


def serial(h):
    return [I] * (h-1)


def wrapper(u):
    return lam(1, app(0, lift(u, 1)))


def advance(t):
    # One step on a single register. Omega steps make no change.
    choices = {one(t, p) for p, a in walk(t) if redex(a)}
    choices.discard(t)
    need(len(choices) == 1, "nonserial register")
    return choices.pop()


def controls():
    for h in range(1, 8):
        args = serial(h)
        n = lam(h+1, app(0, app(1, *args, 1)))
        u = app(n, *args, n)
        # Compute the chain and intersect forward cones to obtain both
        # least (unrestricted) costs for each register.
        seq = [u]
        for _ in range(4*h):
            seq.append(advance(seq[-1]))
        need(len(set(seq)) == len(seq), "folded chain")
        need(seq[h] == wrapper(u) and seq[2*h] == wrapper(wrapper(u)), "wrapper")

        def arm(a, b):
            targets = set(seq[b:])
            return next(i for i, term in enumerate(seq[a:]) if term in targets)

        def price(x, y):
            return max(arm(a, b) for a, b in zip(x, y))

        a, q, d = (0, 2*h), (h, h), (2*h, 0)
        for x, y, v in [(a, q, h), (q, d, h), (a, d, 2*h)]:
            need(price(x, y) == price(y, x) == v, "triangle")
            counts["pair_joins"] += 1

    for size in range(1, 6):
        for perm in permutations(range(size)):
            for mask in range(1 << size):
                hit = {i for i in range(size) if mask & (1 << i)}
                for _ in range(size):
                    hit |= {perm[i] for i in hit}
                # Only cycles meeting the mask should be lost.
                def color(i):
                    return -1 if i in hit else i

                act = {-1: -1}
                for i, j in enumerate(perm):
                    need(act.setdefault(color(i), color(j)) == color(j), "action")
                need(set(act) == set(act.values()), "quotient injection")
                for x in act:
                    y = x
                    for m in range(1, size+2):
                        y = act[y]
                        if x >= 0:
                            z = x
                            for _ in range(m):
                                z = perm[z]
                            need((y == x) == (z == x), "survivor period")
                            counts["survivor_tests"] += 1
                counts["masks"] += 1


def register(g, tag):
    d = lam(g, app(omega, tag, app(0, *serial(g), 0)))
    return app(d, *serial(g), d)


def registers():
    for g, t in product(range(1, 7), (I, omega)):
        a = register(g, t)
        versions = [a]
        for _ in range(5):
            versions.append(app(omega, t, versions[-1]))
        times = {}
        for j in range(5*g+1):
            need(a not in times, "premature register repetition")
            times[a] = j
            a = advance(a)
        for i, j, n in product(range(4), range(4), range(3)):
            p = times[versions[i]]
            r = times[versions[j+n]]
            observed = next(delta for delta in range(len(times)) if p+delta >= r)
            need(observed == g*max(0, j+n-i), "reverse gap")
            counts["register_tests"] += 1


def successor(t):
    return lam(1, app(lift(t, 1), 0, I))


# Normal A123 stage and terminal, using two inert sample endpoint
# programs with variable heads. Their bodies do not run at a Z opening.
s = successor(2)
f0 = lam(5, app(4, 4, 3, 2, app(5, app(2, I)),
                app(4, 4, 3, s, 1, app(3, 4, 3, s), 0)))
g0 = lam(3, app(2, 2, 1, successor(0), app(3, app(0, K)),
                app(1, 2, 1, successor(0)), app(1, 2, 1, 0)))
zero = lam(1, app(0, I))


def layers(m, value, guard):
    for _ in range(m):
        head = [lift(guard, 1)] if guard is not None else []
        packet = app(0, pair(K, lift(value, 1)))
        tail = app(*head, g0, f0, g0, zero)
        value = lam(1, app(*head, f0, f0, g0, zero, packet, tail))
    return value


def code(m):
    return lam(2, layers(m, 0, 1))


def point(h, m, tag, argument):
    rec = app(3, *serial(h), 3, 2, 1, app(omega, 1, 0))
    n = lam(h+3, app(2, I, rec))
    return app(n, *serial(h), n, code(m), tag, argument)

def trace(h, m, g, t):
    need(normal(code(m)), "non-normal layer code")
    a = register(g, t)
    s = point(h, m, t, a)
    nxt = point(h, m, t, app(omega, t, a))
    # The final operand is the register until all three binders are
    # supplied, then the recursive call until the first binder.
    k = 0
    while len(s) == 2:
        need(s[1] == (a if k < h+3 else nxt), "stop classification")
        v, p = s, ()
        while len(v) == 2 and not redex(v):
            v, p = v[0], p+(0,)
        need(redex(v), "expected head")
        s = one(s, p)
        k += 1
        need(k <= h+5, "head fuel")
    need(k == h+5, "early binder")
    need(s == layers(m, nxt, I), "wrong literal child")
    counts["opening_steps"] += k
    paths = [p for p, v in walk(s) if redex(v) and v[0] == I and v[1] in (f0, g0)]
    need(len(paths) == 2*m, "guard count")
    for p in sorted(paths, key=len, reverse=True):
        s = one(s, p)
    need(s == layers(m, nxt, None), "guard removal")
    counts["openings"] += 1


def parallel(t, spine, fire, hold):
    # Exactly one copy of the next spine under construction.
    if t == spine:
        return fire
    if isinstance(t, int) or t == hold:
        return t
    return tuple(parallel(u, spine, fire, hold) for u in t)


def supply(t, spine, hold):
    # A complete round except inside the next spine and the register.
    if isinstance(t, int) or t == spine or t == hold:
        return t
    if redex(t):
        return base["subst"](supply(t[0][0], spine, hold), supply(t[1], spine, hold))
    return tuple(supply(u, spine, hold) for u in t)


def together(h, m, t, blocks):
    a = register(2, t)
    z = point(h, m, t, a)
    spine = z[0][0][0]
    fires = [spine]
    for _ in range(h):
        fires.append(base["base"]["head"](fires[-1], 1))
    x = z
    arg = a
    for _ in range(blocks):
        for src, dst in zip(fires, fires[1:]):
            # Do not traverse a q-redex just created at an earlier layer.
            x = parallel(x, src, dst, a)
        arg = app(omega, t, arg)
    goal = layers(blocks*m, point(h, m, t, arg), None)
    for _ in range(3):
        need(x != goal, "early simultaneous endpoint")
        x = supply(x, spine, a)
    need(x == goal, "simultaneous supplies")
    counts["parallel_tests"] += 1


def check():
    controls()
    registers()
    for h, m, g, t in product((1, 2, 5), (1, 2, 3), (1, 4), (I, omega)):
        trace(h, m, g, t)
    for h, m, t, n in product((1, 2, 5), (1, 3), (I, omega), (1, 2, 4)):
        together(h, m, t, n)
    print(json.dumps(counts, sort_keys=True))


STDIN = r"""import Init

namespace Moving
set_option autoImplicit false
-- A cost after any initial part of a block. All releases pay
-- along the prefix except for a single accumulated bill.
theorem early {a z gain j bill B : Nat}
    (p : z + gain ≤ a + bill)
    (g : j * B ≤ gain)
    (b : bill < j * B) : z < a := by omega

-- A delay h after every block of m phases, with integer scaling by m.
def prev (m j : Nat) := if j = 0 then m-1 else j-1

theorem wrap {m j h a z b : Nat} (pos : 0 < m)
    (step : z + (if j = 0 then h else 0) ≤ a + b) :
    m*z + prev m j * h + h ≤ m*a + j*h + m*b := by
  have t := Nat.mul_le_mul_left m step
  unfold prev
  by_cases c : j = 0
  · subst j
    have e : (m-1)*h + h = m*h := by
      rw [← Nat.succ_mul, show (m-1).succ = m by omega]
    simp only [if_true, Nat.zero_mul, Nat.mul_add] at *
    omega
  · have e : (j-1)*h + h = j*h := by
      rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    simp only [if_neg c, Nat.mul_add, Nat.mul_zero] at *
    omega

-- Strong induction at all argument indices for a given reverse price.
-- A stop either displays an adequate register or gives a smaller join.
theorem reverse (g : Nat) (J : Nat → Nat → Nat → Nat → Prop)
    (split : ∀ a i j z, J a i j z →
      g*(j-i) ≤ a ∨ ∃ c w, w < z ∧ J a (i+c) (j+c) w)
    {a i j z : Nat} (p : J a i j z) : g*(j-i) ≤ a := by
  induction z using Nat.strongRecOn generalizing i j with
  | ind z ih =>
    rcases split a i j z p with h | ⟨c,w,h,q⟩
    · exact h
    · have e := ih w h q
      rwa [Nat.add_sub_add_right] at e

#print axioms early
#print axioms wrap
#print axioms reverse
end Moving"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        check()
    else:
        raise SystemExit("usage: trace.py [--stdin]")
