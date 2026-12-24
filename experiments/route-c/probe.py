"""Probe a proposed list of fixed classes. Never certifies an upper bound."""
import argparse
from itertools import combinations
from beta import compare, lam, parse, subst


I = parse("λx.x")
OMEGA = parse("(λx.x x) (λx.x x)")
Y = parse("λf.(λa.f (a a)) (λa.f (a a))")
T = parse("λa f.f (a a f)")


def diagonal(f, n):
    """(λa b₁…bₙ.F (a a b₁…bₙ)) applied to itself, then to n identities.
    When F is a lambda, inline the displayed call before self-application.
    """
    if n < 0:
        raise ValueError("negative arity")
    call = n, n
    for i in reversed(range(n)):
        call = call, i
    half = subst(f[0], call) if lam(f) else (f, call)
    for _ in range(n + 1):
        half = (half,)
    point = half, half
    for _ in range(n):
        point = point, I
    return point


def generators(f, arity):
    yield "Curry", (Y, f)
    yield "Turing", ((T, T), f)
    for n in range(arity + 1):
        yield f"D{n}", diagonal(f, n)


def example():
    # Two solvable points without beta-normal forms. A third has no head normal form.
    true, false = parse("λp q.p"), parse("λp q.q")
    a, b = ((((1, true), OMEGA),),), ((((0, OMEGA), false),),)
    f = (((((0, true), false), a), b),)
    return f, [a, b]


def probe(f, points, arity, **limits):
    candidates = {f"X{i}": t for i, t in enumerate(points)}
    candidates.update(generators(f, arity))
    for k, t in candidates.items():
        yield f"F {k} vs {k}", compare((f, t), t, **limits)
    for (ka, a), (kb, b) in combinations(candidates.items(), 2):
        yield f"{ka} vs {kb}", compare(a, b, **limits)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("terms", nargs="*", help="closed F followed by proposed solutions, e.g. 'λx.x'")
    p.add_argument("--arity", type=int, default=2, help="largest diagonal arity")
    p.add_argument("--limit", type=int, default=64, help="states per cone")
    p.add_argument("--nodes", type=int, default=256, help="term size cap")
    p.add_argument("--depth", type=int, default=3, help="Böhm observation depth")
    p.add_argument("--fuel", type=int, default=32, help="head steps per node")
    args = p.parse_args()
    if args.terms:
        op, *xs = map(parse, args.terms)
    else:
        op, xs = example()
    for label, (status, evidence) in probe(op, xs, args.arity, limit=args.limit,
                                           nodes=args.nodes, depth=args.depth, fuel=args.fuel):
        print(label, status, evidence)
