"""Two independent readings of supply edges on finite lambda traces."""
import json
import random
import sys

LEAN = r"""import Std
theorem copies {V : Type} (lev : V → Nat) (ok : V → Prop) (p c : Nat)
    (step : ∀ q, p ≤ q → ∃ f : V → V,
       (∀ x, ok x → q+c ≤ lev x → ok (f x) ∧ q ≤ lev (f x) ∧ lev (f x) < q+c) ∧
       (∀ x y, ok x → q+c ≤ lev x → ok y → q+c ≤ lev y → f x = f y → x = y))
    (k : Nat) (e : V) (he : ok e) (le : p + c*k ≤ lev e) :
    ∃ a : List V, a.Nodup ∧ a.length = 2^k ∧ ∀ x ∈ a, ok x ∧ p ≤ lev x := by
  induction k generalizing p with
  | zero =>
      simp at le
      exact ⟨[e], by simp, by simp, by simpa using And.intro he le⟩
  | succ k ih =>
      rw [Nat.mul_succ] at le
      obtain ⟨a, ha, length, good⟩ :=
        ih (p+c) (fun q h => step q (by omega)) (by omega)
      obtain ⟨f, band, inj⟩ := step p (Nat.le_refl _)
      have img (x) (hx : x ∈ a) := band x (good x hx).1 (good x hx).2
      refine ⟨a ++ a.map f, List.nodup_append.mpr ⟨ha, ?_, ?_⟩, ?_, ?_⟩
      · apply List.pairwise_map.mpr
        exact List.Pairwise.imp_of_mem (fun {x y} hx hy ne eq =>
          ne (inj x y (good x hx).1 (good x hx).2 (good y hy).1 (good y hy).2 eq)) ha
      · intro x hx y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact fun eq => (Nat.not_lt_of_ge (good x hx).2) (eq.symm ▸ (img z hz).2.2)
      · rw [List.length_append, List.length_map, length, Nat.pow_succ]
        omega
      · intro x hx
        rcases List.mem_append.mp hx with l | r
        · exact ⟨(good x l).1, Nat.le_trans (by omega) (good x l).2⟩
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp r
          exact ⟨(img z hz).1, (img z hz).2.1⟩
#print axioms copies
"""

EMPTY = frozenset()


def v(name):
    return EMPTY, "v", name, None


def lam(name, body):
    return EMPTY, "l", name, body


def app(t, *args):
    for arg in args:
        t = EMPTY, "a", t, arg
    return t


def mark(t, more):
    return (t[0] | more, *t[1:])


def subst(t, name, val):
    # Only closed operands or rigid free names disjoint from all binders.
    m, kind, a, b = t
    if kind == "v":
        return mark(val, m) if a == name else t
    if kind == "l":
        return t if a == name else (m, kind, a, subst(b, name, val))
    return m, kind, subst(a, name, val), subst(b, name, val)


def literal(t, count, skip):
    """Head steps by explicit substitution. Copy and union the two marks."""
    records = []
    for _ in range(10000):
        if len(records) == count:
            return records
        stack = []
        while t[1] == "a":
            stack.append((t[0], t[3]))
            t = t[2]
        m, kind, a, b = t
        if kind == "v":
            if not stack:
                return records
            t = stack[-1][1]
        elif not stack:
            t = subst(b, a, v("*"))
        else:
            n = len(records)
            roots, u = stack.pop()
            records.append((a, len(stack)+1, m))
            body = subst(b, a, mark(u, {(n, "i")}))
            t = mark(body, roots | {(n, "r")})
            for old, arg in reversed(stack):
                t = mark(app(t, arg), old)
            if n+1 == skip:
                # The outermost frame below the literal omega loop is permanent.
                t = t[3]
    raise AssertionError("visit bound")


def pending(t, count, skip):
    """Closure machine. Read parents from future pops of pending frames."""
    env, stack, records = {}, [], []
    for _ in range(50000):
        if len(records) == count:
            return records
        _, kind, a, b = t
        if kind == "a":
            stack.append((b, env, set()))
            t = a
        elif kind == "v" and a in env:
            t, env, n = env[a]
            if stack:
                stack[-1][2].add((n, "i"))
        elif kind == "v":
            if not stack:
                return records
            t, env, _ = stack[-1]
            stack = []
        elif not stack:
            t = b
            env = {k: val for k, val in env.items() if k != a}
        else:
            u, old, parents = stack.pop()
            n = len(records)
            records.append((a, len(stack)+1, frozenset(parents)))
            if stack:
                stack[-1][2].add((n, "r"))
            env = {**env, a: (u, old, n)}
            t = b
            if n+1 == skip:
                t, env, _ = stack[0]
                stack = []
    raise AssertionError("visit bound")


def both(t, count=None, skip=None):
    a = literal(t, count, skip)
    b = pending(t, count, skip)
    assert a == b
    return a


def I(name="i"):
    return lam(name, v(name))


def row(k):
    def flank(name):
        return [app(v(name), *([I()]*j)) for j in range(k-2)]

    q = flank("q")[::-1]
    central = app(*([I()]*(k-1)), I("last"))
    body = v("t")
    for op in reversed([I(), *flank("p"), central, *q, I()]):
        body = app(op, body)
    pair = app(I(), I())
    return lam("t", app(lam("p", lam("q", body)), pair, pair))


def contract(t, path):
    m, kind, a, b = t
    if not path:
        assert kind == "a" and a[1] == "l"
        return subst(a[3], a[2], b)
    if path[0] == "L":
        return m, kind, contract(a, path[1:]), b
    return m, kind, a, contract(b, path[1:])


def reduce_row(t, k, left):
    start = "RLLRR"
    for path in ["RLR" if left else "RR",
                 start + "R"*(k-1) + "L"*(k-1),
                 start if left else start + "R"*(2*k-2), "RL", "R"]:
        t = contract(t, path)
    return t


def rows():
    for k in range(4, 31):
        t = row(k)
        l, r = (reduce_row(t, k, b) for b in (True, False))
        # Alpha-rename the tracked identity only after finding its image.
        def forget(x):
            m, kind, a, b = x
            if x == I("last"):
                return I()
            if kind == "v":
                return x
            if kind == "l":
                return lam(a, forget(b))
            return app(forget(a), forget(b))

        assert forget(l) == forget(r)
        for s, offset, size in [(t, k, 2*k-1), (l, k-1, 2*k-2), (r, k, 2*k-2)]:
            rec = both(app(s, I("outer"), I()))
            j, = [i for i, (name, _, _) in enumerate(rec) if name == "last"]
            assert rec[-1][0] == "outer" and (j, "r") in rec[-1][2]
            assert sum(h == 2 for _, h, _ in rec[(3 if s == t else 1):j+1]) == offset
            assert sum(h == 2 for _, h, _ in rec[(3 if s == t else 1):]) == size
            if s == t:
                rank = []
                for _, _, parents in rec:
                    rank.append(max([0, *(rank[p]+1 for p, _ in parents)]))
                assert rank[j] >= k-1
    return 27

def run():
    rng = random.Random(170425)

    def gen(depth, names):
        if not depth or rng.randrange(5) == 0:
            return v(rng.choice(names))
        if rng.randrange(3) == 0:
            name = "b"+str(depth)
            return lam(name, gen(depth-1, names + [name]))
        return app(gen(depth-1, names), gen(depth-1, names))

    tests = []
    for _ in range(500):
        m = lam("h", gen(5, ["h"]))
        tests.append(both(app(m, rng.choice([I(), lam("d", app(v("d"), v("d")))]), I()), 14))

    # Descent into a permanent frame. Its operand uses an earlier binding.
    d = lam("d", app(v("d"), v("d")))
    for n in range(2, 30):
        m = app(lam("h", app(d, d, app(v("h"), I()))), I("saved"))
        rec = both(m, skip=n)
        assert rec[-1][0] == "saved" and rec[-1][2] == {(0, "i")}

    # Unrolled F = lambda x a. a x, in a context with two occurrences.
    u = v("stop")
    for j in reversed(range(20)):
        u = app(lam("x"+str(j), lam("a"+str(j),
                app(v("a"+str(j)), v("x"+str(j))))), u)
    rec = both(app(u, u), 80)
    for j in range(3, 80, 2):
        assert (j-2, "i") in rec[j][2]

    return dict(seed=170425, random_cases=len(tests), random_pops=sum(map(len, tests)),
                permanent_descents=28, rising_chain=40, row_sizes=rows())


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert not sys.argv[1:]
        print(json.dumps(run(), indent=2, sort_keys=True))
