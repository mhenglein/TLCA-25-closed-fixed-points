"""Falsification tests for route-c-hidden-trace.md. No decision procedure."""
import beta
import reference
from feedback_rows import apply, contract
from trace_width import visits, I, K

# Literal generators with receiver I and constant prints I.
S = "(λu v.u (t u v))"
F = beta.parse(f"λf g t y z.f f g t ((λx.x) (λx.x)) ((f f g {S} y (g f g {S})) z)")
G = beta.parse(f"λf g t.(f f g {S} ((λx.x) (λx.x)) (g f g {S})) (g f g t)")
W = apply(F, F, G)
R = apply(G, F, G)
ZERO = beta.parse("λu v.v")


def guard(y, t=ZERO):
    return apply(W, t, y, (R, t))


def safe(t, depth=0):
    # One free name. Here W,R and the index are closed.
    if isinstance(t, int):
        return t != depth
    if beta.app(t) and beta.app(t[0]) and beta.app(t[0][0]):
        op, index = t[0][0]
        if op == W and t[1] == (R, index):
            return safe(index, depth)
    return all(safe(child, depth + beta.lam(t)) for child in t)


def inline(t, env, depth=0):
    # A binding stores a flat term as well as a closure to follow at lookup.
    if isinstance(t, int):
        if t < depth:
            return t
        if t-depth < len(env):
            return beta.lift(env[t-depth][2], depth)
        return t - len(env)
    return tuple(inline(u, env, depth+beta.lam(t)) for u in t)


def read(t, steps):
    """Keep earlier pending arguments, including those that never pop."""
    env, stack, rows = (), [], []
    for time in range(1, steps + 1):
        if beta.app(t):
            stack.append((time, t[0], t[1], env))
            t = t[0]
        elif beta.lam(t):
            if not stack:
                return sorted(rows), None
            start, op, arg, saved = stack.pop()
            old = tuple(inline(u, e) for _, _, u, e in reversed(stack))
            rows.append((start, time, (inline(op, saved), inline(arg, saved), *old)))
            env = ((arg, saved, rows[-1][2][1]), *env)
            t = t[0]
        elif t < len(env):
            t, env, _ = env[t]
        else:
            return sorted(rows), (t-len(env), len(stack))
    return sorted(rows), "fuel"


def delay(op, n):
    for _ in range(n):
        op = I, op
    return op


def block():
    # Compare one complete five-pop block against each single-step reducer.
    t = guard((I, 0))
    next_index = beta.parse("λt u v.u (t u v)")[0]
    target = apply(W, ZERO, (I, I), (guard((I, 0), beta.subst(next_index, ZERO)), (R, ZERO)))
    for engine in beta.steps, reference.steps:
        u = (t,)
        for i in reversed(range(5)):
            u = contract(engine, u, (0,) * (i+1))
        assert u == (target,)
    assert safe(t) and safe(target) and not safe((I, 0))


def challenge():
    checked = 0
    leaks = []
    for n in (0, 3, 17, 47):
        # Outer operands stay forever. Delay the first operator by expansion.
        body = apply(delay(F, n), F, G, ZERO, (I, 0), (R, ZERO))
        t = apply(body, guard(0), I)
        rows, stop = read(t, 82 + 3*n)
        assert stop == "fuel"
        assert [(a, b, len(r)-2, *r[:2]) for a, b, r in rows] == visits(t, 82 + 3*n)
        bad = [(a, b) for a, b, r in rows if not all(map(safe, r))]
        assert bad
        leaks.append(max(b-a+1 for a, b in bad))
        late = [r for a, b, r in rows if a > max(j for _, j in bad)]
        assert len(late) >= 24
        assert all(r[-2:] == (guard(0), I) and all(map(safe, r)) for r in late)
        # Re-enter the oldest guard via a selection from the recorded tuple.
        record = late[-1]
        choose = 1
        for _ in record:
            choose = (choose,)
        again, _ = read(apply(choose, *record), 63)
        assert len(again) > len(record) + 10
        assert all(all(map(safe, r)) for _, _, r in again[len(record)+5:])
        checked += len(late)
    assert leaks == sorted(set(leaks)) and leaks[-1] > 100
    # In a longer run insist on actual events above the early threshold.
    deep, _ = read(apply(guard((I, 0)), guard(0), I), 1700)
    long = [r for a, b, r in deep if b-a+1 > leaks[0]]
    assert len(long) > 160 and all(all(map(safe, r)) for r in long)
    print(len(long), "records above the first block bound")
    print(checked, "late records with two permanent arguments, early leak lengths", leaks)


def arity():
    tested = 0
    for m in range(6):
        for s in range(6):
            for n in (0, 1, 7):
                t = apply(delay(apply(0, *([K]*m)), n), *([I]*s))
                pair = (apply(0, beta.lift(t, 1), beta.lift(guard(0), 1)),)
                rows, answer = read((pair, K), 120)
                assert answer == (0, m+s)
                assert len(rows) == 3+n
                tested += 1
    # If changing representatives after a bound is allowed, fake a bare read.
    for lower in (10, 50, 100):
        fake = (delay((I,), lower), 0)
        rows, _ = read(fake, 4*lower)
        assert rows[0][2][1] == 0 and rows[0][1] > lower
    print(tested, "arity checks and 3 fake reads after a bound")


if __name__ == "__main__":
    block()
    challenge()
    arity()
