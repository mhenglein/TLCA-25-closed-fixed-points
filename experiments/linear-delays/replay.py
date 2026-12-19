"""Literal β checks for linear-delays.md. No inference from a search bound."""
from pathlib import Path
import runpy
import sys

assert __debug__, "run without -O"

engine = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                            "fixed-descent" / "control.py"))
app, lam, steps, named = (engine[k] for k in
                          ("app", "lam", "steps", "named_step"))

I = lam(1, 0)
K = lam(2, 1)
KP = lam(2, 0)
delta = lam(1, app(0, 0))
omega = app(delta, delta)
J = lam(3, app(omega, 1, app(0, 2, 2, 1, 0)))
counter = 0


def edge(t, p, u):
    global counter
    assert named(t, p) == u
    counter += 1
    return u


def all_edges(t):
    return [(p, edge(t, p, u)) for p, u in steps(t)]


def one(t):
    moves = [(p, u) for p, u in all_edges(t) if u != t]
    assert len(moves) == 1, len(moves)
    return moves[0][1]


def expect(t, target, cap=500):
    """Outermost until the written target, ignoring identical self-loop steps."""
    for _ in range(cap):
        if t == target:
            return
        for p, u in steps(t):
            edge(t, p, u)
            if t != u:
                t = u
                break
        else:
            raise AssertionError((t, target))
    raise TimeoutError("UNKNOWN")


def wrap(t, depth=0):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return (wrap(t[0], depth+1),)
    return app(depth, wrap(t[0], depth), wrap(t[1], depth))


def code(t):
    c = lam(1, wrap(t))
    assert not list(steps(c))
    expect(app(c, I), t)
    return c


def pieces(t):
    yield t
    if isinstance(t, tuple):
        for child in t:
            yield from pieces(child)


def arity(t):
    n = 0
    while isinstance(t, tuple) and len(t) == 2:
        n += 1
        t = t[0]
    return n


def sites(t, n, depth=0):
    if isinstance(t, int):
        return int(t == depth + n)
    return sum(sites(c, n, depth + (len(t) == 1)) for c in t)


def protected():
    old = lam(2, app(omega, 0, app(1, 1, 0)))
    pending = one(app(old, old, 0))
    paths = [p for p, u in all_edges(pending) if u != pending]
    assert () in paths and any(p[:2] == (0, 0) for p in paths)

    b = lam(3, app(0, app(2, I), 1))
    t = lam(2, app(0, 1, 1))
    bc, tc = code(b), code(t)
    m = lam(4, app(0, bc, I, 1, app(0, 3, 3, 2, app(0, tc, I, 1), 0)))
    d = lam(3, app(2, 2, 1, app(1, tc, 0)))
    ell = lam(1, app(0, I))
    assert not list(steps(m)) and not list(steps(d))
    s = app(d, d, ell, 0)
    for _ in range(3):
        (_, s) = all_edges(s)[0]
    assert s == app(d, d, ell, app(ell, tc, 0))
    expect(s[1][0], t)

    printers = [app(I, J, J, 0, I)]
    for _ in range(3):
        printers.append(one(printers[-1]))
    assert [arity(x) for x in printers] == [4, 3, 2, 1]
    assert [sites(x, 0) for x in printers] == [1, 1, 1, 2]
    cell = one(printers[-1])
    assert cell == app(omega, 0, printers[0])
    assert one(printers[0]) == app(J, J, 0, I)

    calls = [app(I, m, m, 0, 1, I)]
    for _ in range(4):
        calls.append(one(calls[-1]))
    assert [arity(x) for x in calls] == [5, 4, 3, 2, 1]
    assert [sites(x, 0) for x in calls] == [1]*5
    assert [sites(x, 1) for x in calls] == [1, 1, 1, 1, 2]
    fired = one(calls[-1])
    assert fired == app(I, bc, I, 1, app(I, m, m, 0, app(I, tc, I, 1), I))

    # Check proper subterms using the closed control with state and label I.
    closed = [app(I, m, m, I, I, I)]
    for _ in range(4):
        closed.append(one(closed[-1]))
    for v in printers:
        for term in pieces(app(omega, I, v)):
            assert term not in closed
    for v in closed:
        assert all(p not in closed for p in list(pieces(v))[1:])

    out = printers[0]
    for n in range(1, 17):
        for _ in range(4):
            out = one(out)
        assert sites(out, 0) == n+1
    expect(app(K, I, app(omega, I, out)), I)
    print("pending phases 5 + 4, 16 guarded cells, old internal step confirmed")

def nest(fs, val):
    for f in reversed(fs):
        val = app(f, val)
    return val


def delay(d, f):
    args = list(reversed(range(d)))
    h = lam(d+1, app(args[0], app(d, *args[1:], f)))
    r = lam(1, app(0, *([f]*d)))
    l = lam(d+1, nest(args, d))
    return args, h, r, l


def powers():
    # Use Ω as the hidden end of an open d-argument prefix.
    for d in range(1, 8):
        args, h, r, l = delay(d, omega)
        for k in range(1, d+1):
            val = app(d, *args[k:], *([omega]*k))
            target = lam(d, nest(args[:k], val))
            expect(nest([h]*k, 0), target)
            assert sites(target, 0) == 1
            assert all(sites(target_body(target, d), i) == 1 for i in args)
        expect(app(r, app(h, 0)), app(omega, app(0, *([omega]*d))))
        expect(app(h, app(l, 0)), lam(d, nest(args, app(omega, d))))
        expect(app(l, app(r, 0)), target)
        expect(app(r, app(l, 0)), nest([omega]*d, 0))

        neg = lam(1, app(0, KP, K))
        _, _, rn, ln = delay(d, neg)
        for value, other in ((K, KP), (KP, K)):
            wanted = other if d % 2 else value
            expect(app(rn, app(ln, value)), wanted)
            expect(app(rn, app(ln, wanted)), value)
    print("28 prefixes, 28 maps at Ω, inverse checked on a two-cycle")


def target_body(t, d):
    for _ in range(d):
        t, = t
    return t


LEAN = """namespace ShiftTest

def it {A : Type} (f : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => f (it f n x)

theorem plus {A : Type} (f : A → A) (r s : Nat) (x : A) :
    it f (r+s) x = it f s (it f r x) := by
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg f ih

theorem hom {A B : Type} {f : A → A} {g : B → B} {r : A → B}
    (h : ∀ x, r (f x) = g (r x)) (p : Nat) (x : A) :
    r (it f p x) = it g p (r x) := by
  induction p with
  | zero => rfl
  | succ p ih => exact (h _).trans (congrArg g ih)

theorem back {A : Type} (f : A → A) (p d : Nat) (x : A)
    (hx : it f (p+1) x = x) :
    it f d (it f (p*d) x) = x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← plus, Nat.mul_succ, Nat.add_right_comm (p*d) p (d+1),
        ← Nat.add_assoc (p*d) d 1, Nat.add_assoc (p*d+d) 1 p,
        Nat.add_comm 1 p, plus, plus f (p*d) d, ih, hx]

theorem periods {A B : Type} (f : A → A) (g : B → B)
    (r : A → B) (l : B → A) (d p : Nat)
    (rh : ∀ x, r (f x) = g (r x)) (hl : ∀ y, l (g y) = f (l y))
    (lr : ∀ x, l (r x) = it f d x) (rl : ∀ y, r (l y) = it g d y) :
    (∀ x, it f (p+1) x = x →
      it g (p+1) (r x) = r x ∧ l (it g (p*d) (r x)) = x) ∧
    (∀ y, it g (p+1) y = y →
      it f (p+1) (l (it g (p*d) y)) = l (it g (p*d) y) ∧
      r (l (it g (p*d) y)) = y) := by
  constructor
  · intro x hx
    constructor
    · rw [← hom rh, hx]
    · rw [← hom rh, lr, back f p d x hx]
  · intro y hy
    constructor
    · rw [← hom hl, ← plus, Nat.add_comm, plus, hy]
    · rw [rl, back g p d y hy]

theorem bounded {A : Type} (t : A → A) (loss : A → Prop)
    (step : ∀ x, loss x → loss (t x))
    (i j : Nat) (ij : i < j) (c : A → A)
    (closed : ∀ x, loss x → loss (c x))
    (eq : ∀ x, it t i x = c (it t j x)) :
    ∀ (x : A) (n : Nat), loss (it t n x) → loss (it t i x) := by
  have later (x : A) (n m : Nat) (le : n ≤ m)
      (h : loss (it t n x)) : loss (it t m x) := by
    induction le with
    | refl => exact h
    | step _ ih => exact step _ ih
  have prev (x : A) (h : loss (it t (i+1) x)) : loss (it t i x) := by
    rw [eq]
    exact closed _ (later x (i+1) j ij h)
  have shrink (x : A) (n : Nat) (h : loss (it t (n+i) x)) :
      loss (it t i x) := by
    induction n with
    | zero => rw [Nat.zero_add] at h; exact h
    | succ n ih =>
      apply ih
      rw [plus]
      apply prev
      rw [← plus, ← Nat.add_assoc, Nat.add_comm n i, Nat.add_assoc,
          Nat.add_comm i (n+1)]
      exact h
  intro x n h
  exact shrink x n (later x n (n+i) (Nat.le_add_right _ _) h)

#print axioms bounded
#print axioms periods
end ShiftTest"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        assert len(sys.argv) == 1
        protected()
        powers()
        print(counter, "contractions cross-checked by named substitution")
