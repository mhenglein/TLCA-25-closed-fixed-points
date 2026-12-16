"""§67. Check the open transport equation using de Bruijn beta only.

Small terminating inputs. The ordinary proof also treats arbitrary
reduction histories, including ones without a normal form.
"""
from check import counts, ident, lam, parse, spine
from state_calls import move, probes_of, redexes


def nf(term):
    for _ in range(1000):
        p = next(redexes(term), None)
        if p is None:
            return term
        term = move(term, p)
        counts["beta steps"] += 1
    raise AssertionError("UNKNOWN: test did not normalize in budget")


def clause(head, args):
    return "(" + " ".join([head, *args]) + ")" if args else head


def bind(names, body):
    return "(λ" + " ".join(names) + "." + body + ")" if names else body


def vars_at(term, env):
    if isinstance(term, int):
        return {env[term]}
    if lam(term):
        return vars_at(term[0], [None, *env])
    return vars_at(term[0], env) | vars_at(term[1], env)


def take(body, names):
    for _ in names:
        if not lam(body):
            return None
        body = body[0]
    return body


def test(source, n, keep, expected=True):
    op = "(" + source + ")"
    probes_of(source)
    xs = ["x" + str(j) for j in range(n)]
    ys = [xs[j] for j in keep]
    cs = [x for x in xs if x not in ys]
    shadow = bind(xs, clause("b", ys))
    # Use the open test first. No eta rule in the normalizer.
    sh = take(nf(parse(bind(["b"], op + " " + shadow)))[0], xs)
    passes = sh is not None and not vars_at(sh, xs[::-1] + ["b"]).intersection(cs)
    assert passes == expected, (source, keep, passes)
    if not passes:
        counts["rejected shadows"] += 1
        return

    eta = bind(xs, clause("g", xs))
    template = take(nf(parse(bind(["g"], op + " " + eta)))[0], xs)
    assert template is not None
    image = bind(xs, clause("r", ys + [bind(["w"], clause("t", [clause("w", cs)]))]))

    def view(m, env, lift):
        if isinstance(m, int):
            name = env[m]
            if lift:
                assert name not in [*cs, "g"]
            return image if name == "g" else name
        if lam(m):
            z = "z" + str(len(env))
            return bind([z], view(m[0], [z, *env], lift))
        h, args = spine(m)
        if lift and isinstance(h, int) and env[h] == "g":
            assert len(args) >= n
            a = [view(args[j], env, True) for j in keep]
            lost = [view(args[j], env, False) for j in range(n) if j not in keep]
            path = bind(cs, clause("w", lost))
            v = bind(["w"], clause("v", [path]))
            tail = [view(arg, env, True) for arg in args[n:]]
            counts["transported calls"] += 1
            return clause("r", [*a, v, *tail])
        return clause(view(m[0], env, lift), [view(m[1], env, lift)])

    new = bind(["r", *ys, "v"], view(template, xs[::-1] + ["g"], True))
    trans = bind(["r"], image)

    def eq(free, lhs, rhs):
        assert nf(parse(bind(free, lhs))) == nf(parse(bind(free, rhs))), source
        counts["open equations"] += 1

    # Transport before substituting any actual recursion.
    eq(["t", "r"], op + " " + image, trans + " " + clause(new, ["r"]))
    # Decode at I without dropping the n binders.
    restore = bind(ys + ["v"], "v " + bind(cs, clause("g", xs)))
    eq(["g"], bind(["t"], trans) + ident + restore, eta)
    # Constant output at the other end of the test.
    eq(["r"], bind(["t"], trans) + " (λa i.i) r",
       bind(xs, clause("r", ys + ["(λw i.i)"])))
    counts["tested shadows"] += 1


if __name__ == "__main__":
    for row in [
        ("λg c.g (λu.c u)", 1, []),
        ("λg c.g (g c)", 1, []),
        ("λg c d s.s (g (c d)) (g (d c))", 1, []),
        ("λg c d s.s (g (d g c)) (g (g (λa.c a d))) g", 1, []),
        ("λg c d s.s (g d) (g (λz.d z c))", 1, []),
        ("λg c d s.s (g ((λp a.a) c d)) (g c)", 1, []),
        ("λg c.g (λz.z)", 1, []),
        ("λg c d.g", 1, []),
        ("λg c.(λx.x c) g", 1, []),
        ("λg c.(g (λz.z)) (g c)", 1, []),
        ("λg c d.g d c", 2, []),
        ("λg c d e.g (g (d c e) d e) d (c d)", 3, [1]),
        ("λg c d e.g (d c) (g c d e) (g e d c)", 3, [1]),
        ("λg c d e s.s (g d d e) (g c (g c d e) e)", 3, [1, 2]),
        ("λg c d.g c", 3, [0]),
        ("λg c.g", 3, [2]),
        ("λg c d e.g e", 3, [2]),
        ("λg c d.g c", 3, [1], False),
        ("λg c d e.g (d e) (c e)", 4, [3]),
        ("λg c d.g d c", 2, [1], False),
        ("λg c.g c", 3, [1]),
        ("λg.g", 3, [2]),
        ("λg c.c", 1, [], False),
        ("λg c d.d c (g d)", 1, [], False),
        ("λg c.g (λd.d) c", 1, [], False),
    ]:
        test(*row)
    print(dict(counts))
