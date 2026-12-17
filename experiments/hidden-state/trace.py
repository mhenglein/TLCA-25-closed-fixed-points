"""State recovery by literal subterm replacement and forward beta controls."""
import json
from collections import Counter
from functools import cache
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs/trace.py"))
var, lam, app, sub, step, at, get, I, arity = (
    beta[k] for k in "var lam app sub step at get I arity".split())
sys.setrecursionlimit(5000)
a, n, p, q, b, c, t, w, v, x, h = map(var, "a n p q b c t w v x h".split())
K = lam("u l", var("u"))
old = {"n", "a0"}


def name(s, j):
    return var(s+str(j))


def fill(u, j, state):
    return sub(sub(u, "a", name("a", j)), "n", state)


@cache
def size(u):
    if u.op == "var":
        return 1
    return 1+size(u.y)+(size(u.x) if u.op == "app" else 0)


@cache
def replace(u, atom):
    if u is atom:
        return b
    if u.op == "var":
        return u
    if u.op == "lam":
        return lam(u.x, replace(u.y, atom))
    return app(replace(u.x, atom), replace(u.y, atom))


def recover(u, atom):
    result = replace(u, atom)
    if result.free & old:
        return None
    assert sub(result, "b", atom) is u
    return result


def decide(sigma, tau):
    atom = fill(sigma, 0, n)
    bound = 2 if "a" in tau.free else size(atom)+1
    m = n
    for j in range(bound):
        m = fill(tau, j, m)
        if "n" not in tau.free and j == 0 and recover(fill(sigma, 1, m), atom) is None:
            return None
        if recover(m, atom) is not None:
            return j+1
    return None


def direct(sigma, tau, offset, limit):
    # Independent grammar recognition at a later starting position. Test
    # every required intermediate state, without the first-recovery shortcut.
    m = n
    for j in range(offset):
        m = fill(tau, j, m)
    forbidden = {"n"} | {"a"+str(j) for j in range(offset+1)}
    packet = fill(sigma, offset, m)

    @cache
    def from_packet(u):
        if u.op == "var":
            ok = u.x not in forbidden
        elif u.op == "lam":
            ok = from_packet(u.y)
        else:
            ok = from_packet(u.x) and from_packet(u.y)
        return ok or u is packet

    for j in range(offset, offset+limit):
        m = fill(tau, j, m)
        if not from_packet(fill(sigma, j+1, m)):
            return None
        if from_packet(m):
            return j-offset+1
    return None


def syntax():
    e = var("e")
    atoms = [a, n, I, lam("e", app(e, n)), lam("e", app(a, e))]
    small = [app(u, z) for u in (a, n) for z in atoms]
    sample = [a, n]+small+[app(u, z) for u in small for z in atoms]
    sample += [app(u, z) for u in (a, n) for z in small]
    counts = Counter()
    replayed = 0
    for tau in sample:
        assert tau.normal
        for sigma in sample:
            k = decide(sigma, tau)
            for offset in (0, 2):
                assert direct(sigma, tau, offset, 16) == k
            counts[str(k)] += 1
            if k is not None:
                assert control(sigma, tau)["k"] == k
                replayed += 1
    for r in range(1, 19):
        s = app(n, *([I]*r))
        assert decide(s, app(n, I)) == direct(s, app(n, I), 1, 21) == r
    assert decide(app(a, app(a, n)), app(a, n)) is None
    assert decide(app(a, n), n) is None
    assert decide(app(a, n), app(a, app(n, n))) is None
    assert decide(n, app(a, n)) is None
    return dict(templates=len(sample), first=dict(sorted(counts.items())),
                replayed=replayed, unary=18)


def stage(f, g, key, local, child):
    return app(f, f, g, local, key, I, child, app(g, f, g, local, key, I))


@cache
def guard(u):
    if u.op == "var":
        return u
    if u.op == "lam":
        return lam(u.x, guard(u.y))
    return app(t, guard(u.x), guard(u.y))


@cache
def identities(u):
    if u.op == "var":
        return u
    if u.op == "lam":
        return lam(u.x, identities(u.y))
    if u.x is I:
        return identities(u.y)
    return app(identities(u.x), identities(u.y))


def control(sigma, tau):
    k = decide(sigma, tau)
    assert k is not None
    states, seen = [n], []
    for j in range(k+1):
        seen.append(fill(sigma, j, states[-1]))
        states.append(fill(tau, j, states[-1]))
    packet = seen[0]
    W, P = recover(seen[1], packet), recover(states[k], packet)
    assert W and P
    d = [b]
    for j in range(1, k+1):
        formula = sub(sub(W, "a1", name("a", j)), "b", d[-1])
        assert formula is recover(seen[j], packet)
        d.append(formula)
    last = fill(tau, k, P)
    assert last is recover(states[-1], packet)

    r, code, tag = map(var, ["r", "code", "tag"])
    plain = lam("r code tag", app(code, app(r, r, code, tag)))
    slow = lam("u r code tag", app(code, app(r, I, r, code, tag)))
    F0 = lam("x n a c", stage(p, q, sigma, c, app(c, app(x, tau))))

    def payload(theta):
        z = app(plain, plain, F0, theta, last)
        for j in range(k, 0, -1):
            local = name("c", j)
            child = guard(z) if j == 1 else z
            z = lam("a%d c%d" % (j, j), stage(p, q, d[j], local, app(local, child)))
        assert z.normal
        return z

    front, back = payload(I), payload(K)
    f = lam("p q c b t w v", app(p, p, q, c, b, I, app(c, front),
                                 app(stage(p, q, b, c, w), v)))
    g = lam("p q c b t", app(stage(p, q, b, c, app(c, back)), app(q, p, q, c, b, I)))
    assert f.normal and g.normal and not f.free and not g.free

    def install(u):
        return sub(sub(u, "p", f), "q", g)

    F = install(F0)
    assert not F.free

    def exposed(theta, j, delayed=False):
        half = [slow, I, slow] if delayed else [plain, plain]
        cur = app(*half, F, theta, states[j])
        widths = []
        while cur.op == "app":
            widths.append(arity(cur))
            cur = step(cur)
        assert widths == ([5] if delayed else [])+[4, 3, 2, 2, 1]
        assert cur.x == "a" and cur.y.x == "c"
        body = sub(sub(get(cur, "dd"), "a", name("a", j)), "c", name("c", j))
        return lam("a%d c%d" % (j, j), body)

    def check(theta, raw):
        actual = sub(sub(install(raw), "t", I), "b", packet)
        # Clear only the identity guards in the first old operand.
        decoded = at(actual, "ddlrr", identities)
        expected = app(plain, plain, F, theta, states[-1])
        for j in range(k, 0, -1):
            layer = exposed(theta, j)
            assert get(layer, "ddlrr") is app(plain, plain, F, theta, states[j+1])
            expected = at(layer, "ddlrr", lambda _: expected)
        assert decoded is expected
        return actual

    V = check(I, front)
    U = check(K, back)
    c0 = name("c", 0)
    left = stage(f, g, packet, c0, app(c0, U))
    right = stage(f, g, packet, c0, app(c0, V))
    for _ in range(7):
        left = step(left)
    for _ in range(5):
        right = at(right, "r", step)
    assert left is right
    om = lam("l", app(var("l"), var("l")))
    divergent = app(om, om)
    assert step(divergent) is divergent
    delayed = exposed(divergent, 0, True)
    assert get(delayed, "ddlrr") is app(slow, I, slow, F, divergent, states[1])
    return dict(k=k, normal=True, common=True, delayed=True)


LEAN = r"""import Init
namespace Histories
variable {A B : Type}

def iter (f : A → A) : Nat → A → A
  | 0, x => x
  | k+1, x => f (iter f k x)

def path (f : A → A) (x : Nat → A) := ∀ i, f (x (i+1)) = x i

theorem fromLater {f : A → A} {x : Nat → A} (p : path f x) (k i : Nat) :
    iter f k (x (i+k)) = x i := by
  induction k generalizing i with
  | zero => rfl
  | succ k h =>
    rw [iter, Nat.add_succ, ← Nat.succ_add, h, p]

variable {f : A → A} {g : B → B} {m : B → A} {r : A → B} {d : Nat}

def lift (m : B → A) (y : Nat → B) (i : Nat) := m (y i)
def back (r : A → B) (x : Nat → A) (i : Nat) := r (x (i+1))

theorem inverse
    (fg : ∀ y, f (m y) = m (g y))
    (rm : ∀ y, r (m y) = g y)
    (mr : ∀ z, m (r (iter f d z)) = f (iter f d z)) :
    (∀ x, path f x → path g (back r x) ∧ lift m (back r x) = x) ∧
    (∀ y, path g y → path f (lift m y) ∧ back r (lift m y) = y) := by
  constructor
  · intro x p
    have a (i : Nat) : m (r (x (i+1))) = x i := by
      have h := mr (x (i+1+d))
      rw [fromLater p, p] at h
      exact h
    constructor
    · intro i
      unfold back
      rw [← rm, a]
    · exact funext a
  · intro y p
    constructor
    · intro i
      unfold lift
      rw [fg, p]
    · funext i
      unfold back lift
      rw [rm, p]

theorem samePeriod (r : A → B) {x : Nat → A} {k : Nat}
    (p : ∀ i, x (i+k) = x i) (i : Nat) :
    back r x (i+k) = back r x i := by
  unfold back
  rw [Nat.add_right_comm, p]
#print axioms inverse
#print axioms samePeriod
end Histories
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        pairs = [(app(a, n), app(a, n)), (app(a, app(n, I), I), app(a, app(n, I))),
                 (app(n, *([I]*7)), app(n, I)), (a, a),
                 (app(n, n), app(n, n)), (n, app(n, n))]
        print(json.dumps(dict(syntax=syntax(), controls=[control(*pair) for pair in pairs]),
                         indent=2))
