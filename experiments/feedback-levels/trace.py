"""Beta traces of a labelled word and the phase test for Lean stdin."""
from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

previous = run_path(str(Path(__file__).resolve().parents[1] / "level-proof/trace.py"))
A, I, R, app, at, lam, one, pos, step, steps, sub, var = (
    previous[k] for k in "A I R app at lam one pos step steps sub var".split())
delta = previous["beta"]["omega"]
omega = app(delta, delta)
a, d, p, v, w = map(var, "adpvw")
choose = lam("aa bb cc", app(var("aa"), var("bb")))


def word(parameters):
    result = p
    for parameter in reversed(parameters):
        result = A(parameter, result)
    return lam("p", result)


def tag(t, g):
    return lam("a d w v", app(v, a, app(d, *([I]*g), d, w), app(omega, t)))


def half(m, g):
    args = ["u"+str(i) for i in range(g)]
    return lam(" ".join(args+["d", "w"]), app(w, m, d, w, choose))


def X(m, l, t, g):
    return app(half(m, g), *([I]*g), half(l, g), tag(t, g))


@cache
def db(q, env=()):
    """Use de Bruijn indices for a second, capture-avoiding implementation."""
    if q.op == "var":
        return env.index(q.x) if q.x in env else q.x
    if q.op == "lam":
        return ("L", db(q.y, (q.x,)+env))
    return ("A", db(q.x, env), db(q.y, env))


@cache
def walk(q, depth, amount, value=None):
    # Without value, lift indices by amount. With value, eliminate one binder.
    if type(q) is int:
        if q == depth and value is not None:
            return walk(value, 0, depth)
        return q if q < depth else q+amount
    if type(q) is str:
        return q
    if q[0] == "L":
        return ("L", walk(q[1], depth+1, amount, value))
    return ("A", walk(q[1], depth, amount, value), walk(q[2], depth, amount, value))


@cache
def singles(q):
    if type(q) is not tuple:
        return frozenset()
    if q[0] == "L":
        return frozenset(("L", b) for b in singles(q[1]))
    _, x, y = q
    out = {("A", x1, y) for x1 in singles(x)}
    out.update(("A", x, y1) for y1 in singles(y))
    if type(x) is tuple and x[0] == "L":
        out.add(walk(x[1], 0, -1, y))
    return frozenset(out)


def passive(q, operator=False):
    if type(q) is not tuple:
        return [operator] if q == "hole" else []
    if q[0] == "L":
        return passive(q[1])
    return passive(q[1], True) + passive(q[2])


def head(q):
    assert q[0] == "A"
    _, x, y = q
    if x[0] == "L":
        return walk(x[1], 0, -1, y)
    return ("A", head(x), y)


def stops(m, l, t, g):
    """Compare the entire spine against its literal predicted stops."""
    q = X(m, l, t, g)
    successor = X(l, l, t, g)
    assert not q.free
    last = [tag(t, g)]*(g+2) + [choose]*4 + [app(omega, t)]*3 + [successor]
    for y in last:
        assert q.op == "app" and q.y is y
        q1 = step(q)
        assert head(db(q)) == db(q1)
        q = q1
    assert q.op == "lam" and q is sub(m.y, "p", successor)
    return len(last)


def advance_open_word(m, length):
    """Pre-open independently at the root and in a pending call at the bottom."""
    assert m.op == "lam"
    q = at(m, "d"+(pos+"r")*(length-1)+pos, lambda u: steps(u, 4))
    q = at(q, "dd", lambda u: steps(u, 5))
    assert find_free(q.y, "p") == [False]
    return q


def find_free(q, name, operator=False):
    if name not in q.free:
        return []
    if q.op == "var":
        return [operator]
    if q.op == "lam":
        return find_free(q.y, name)
    return find_free(q.x, name, True) + find_free(q.y, name)


def prepayment(m, t, g):
    """Enumerate all ordinary steps directly at every unpaid literal stop."""
    count = 0
    q = X(m, m, t, g)
    for n in range(g+2, 0, -1):
        def apply(op, *args):
            for y in args:
                op = ("A", op, y)
            return op

        def build(xs, ys, ts):
            # Rebuild the two possible open bodies below the unspent binders.
            def arm(z, k):
                core = apply(0, z, 1, 0, db(choose))
                for _ in range(k):
                    core = ("L", core)
                return core
            tagged = ("L", ("L", ("L", ("L",
                apply(0, 3, apply(2, *([db(I)]*g), 2, 1), apply(db(omega), ts))))))
            right = arm(ys, g+2)
            if n == 1:
                return apply(("L", apply(0, xs, right, 0, db(choose))), tagged)
            return apply(arm(xs, n), *([db(I)]*(n-2)), right, tagged)
        m0, t0 = db(m), db(t)
        assert build(m0, m0, t0) == db(q)
        # The tag itself contains a literal self-reducing Ω.
        expected = {db(q), db(step(q))}
        for r in singles(m0):
            expected.add(build(r, m0, t0))
            expected.add(build(m0, r, t0))
        for u in singles(t0):
            expected.add(build(m0, m0, u))
        assert singles(db(q)) == expected
        count += len(expected)
        q = step(q)
    return count


def run():
    counts = {"literal_drivers": 0, "head_stops": 0, "single_targets": 0,
              "passive_reducts": 0, "phase_edges": 0}
    labels = [I, omega, app(I, I), app(omega, choose)]
    for length, h in product(range(1, 6), [2, 3, 7]):
        g = length*h + 6
        m = word(([omega, app(I, I), choose]*2)[:length])
        other = advance_open_word(m, length)
        for a in range(length):
            b = (a+1) % length
            credit = lambda i: (length-i)*h if i else 0
            assert credit(b) + h == credit(a) + (g+2-8 if a == 0 else 0)
            counts["phase_edges"] += 1
        for t, x, y in product(labels, [m, other], [m, other]):
            counts["head_stops"] += stops(x, y, t, g)
            counts["literal_drivers"] += 1
        if h == 2:
            counts["single_targets"] += prepayment(m, app(I, omega), g)
    # Isolate the self-reducing term in the tag.
    counts["single_targets"] += prepayment(word([I]), I, 8)
    # Test passivity at all stops within four single beta steps.
    hole = var("hole")
    sources = [A(I, hole), R(one, I, hole)]
    for start in sources:
        seen, layer = set(), {db(start)}
        for depth in range(5):
            for q in layer:
                assert passive(q) == [False]
            seen |= layer
            if depth < 4:
                layer = {r for q in layer for r in singles(q)} - seen
        counts["passive_reducts"] += len(seen)
    return counts


# Reuse the definition of parallel joins, the grid proof and word convention.
LEAN = previous["LEAN"].split("def Exit ")[0] + r"""
variable {S T : Type} (source : S → Closed) (endpt : T → Closed)
  (weight : T → Nat) (credit : S → Nat) (H : Nat)

def Hit (b : Nat) :=
  ∃ s i n, Near (source s) (endpt i) n ∧ n + credit s + weight i ≤ b

def Advance (A : Closed → Closed → Closed) :=
  ∀ s c y n, Near (source s) (A c y) n →
  (∃ u k, Near (source u) y k ∧ k + credit u + H ≤ n + credit s) ∨
  Hit source endpt weight credit (n + credit s)

theorem descendPhase (rule : Advance source endpt weight credit H A)
    (l : List Closed) (s : S) (b : Near (source s) (Words A l y) n) :
    (∃ u k, Near (source u) y k ∧ k + credit u + l.length * H ≤ n + credit s) ∨
    Hit source endpt weight credit (n + credit s) := by
  induction l generalizing s n with
  | nil => exact .inl ⟨_,_,b,by simp⟩
  | cons c l ih =>
    rcases rule s c _ _ b with ⟨u,k,a,v⟩ | hit
    · rcases ih u a with ⟨u',k',w,g⟩ | ⟨u',i,m,w,g⟩
      · refine .inl ⟨_,_,w,?_⟩
        rw [List.length_cons, Nat.succ_mul]
        omega
      · exact .inr ⟨_,_,_,w,by omega⟩
    · exact .inr hit

def Cheap (A : Closed → Closed → Closed) (E : T → Closed) (W : T → Nat) (rate : Nat) :=
  ∀ i, ∃ (l : List Closed) (c : Nat), Near (E i) (Words A l (E i)) c ∧
                      c < W i ∧ c < l.length * rate

theorem noHit (rule : Advance source endpt weight credit H A)
    (cheap : Cheap A endpt weight H) (b : Nat) :
    ¬ Hit source endpt weight credit b := by
  induction b with
  | zero =>
    rintro ⟨s,i,n,_,a⟩
    obtain ⟨_,_,_,w,_⟩ := cheap i
    omega
  | succ b ih =>
    rintro ⟨s,i,n,p,r⟩
    obtain ⟨l,c,q,w,g⟩ := cheap i
    rcases descendPhase source endpt weight credit H rule l s (triangle p q)
        with ⟨u,k,a,v⟩ | ⟨u,j,k,a,v⟩
    · exact ih ⟨u,i,k,a,by omega⟩
    · exact ih ⟨u,j,k,a,by omega⟩

theorem allWords (rule : Advance source endpt weight credit H A)
    (cheap : Cheap A endpt weight H) (l : List Closed) (s : S)
    (b : Near (source s) (Words A l y) n) :
    ∃ u k, Near (source u) y k ∧ k + credit u + l.length * H ≤ n + credit s := by
  exact (descendPhase source endpt weight credit H rule l s b).resolve_right
    (noHit source endpt weight credit H rule cheap _)

#print axioms noHit
#print axioms allWords
end Level
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(run(), indent=2))
