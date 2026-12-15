"""§68. Missing variables inside a pair, without pair eta or function eta.

The finite fixtures normalize on formal input letters. The theorem
only assumes a single test against a pattern with holes.
"""
from check import counts, ident, parse, spine
from continuation import bind, clause, nf, take, vars_at
from state_calls import probes_of


cases = [
    ("λg s.s (λu.(g (λp q.p)) ((g (λp q.q)) u)) (λu.(g (λp q.q)) ((g (λp q.p)) u))", True),
    ("λg s.s (λu.(g (λp q.q)) u) (λu.(g (λp q.p)) u)", True),
    ("λg s.s (λu.(g (λp q.q)) (s u)) (λu.(g (λp q.p)) (u s))", True),
    ("λg s.s (λu.(g (λp q.q)) (s u)) (λu.s ((g (λp q.p)) (u s)))", False),
    ("λg s.s (g (λp q.q)) (g (λp q.p))", True),
    ("λg s.s (λu.u) (λu.(g (λp q.p)) u)", False),
    ("λg s.s (λu.s u) (λu.u s)", False),
    ("λg s.s (λu.(g (λp q.p)) (λa.u a)) (λv.(g (λp q.q)) (λz.v (z s)))", True),
    ("λg s.s (λu.(g (λp q.p)) (λa.u a)) (λv.(g (λp q.p)) (λz.v (z s)))", True),
]


def view(rs, keep):
    result = []
    for r, k in zip(rs, keep):
        result.append(bind(["u"], clause(r, list(k))))
    return bind(["s"], clause("s", result))


def read(t, env):
    if isinstance(t, int):
        return env[t]
    if len(t) == 1:
        x = "z" + str(len(env))
        return bind([x], read(t[0], [x] + env))
    return clause(read(t[0], env), [read(t[1], env)])


def extract(op, keep):
    body = take(nf(parse(bind(["a", "b"], op + " " + view(["a", "b"], keep)))), "abs")
    name, args = spine(body)
    assert name == 0 and len(args) == 2
    return [take(x, "u") for x in args]


def vector(xs):
    return bind(["k"], clause("k", xs))


def proj(x, j, size=2):
    names = ["p" + str(k) for k in range(size)]
    return clause(x, [bind(names, names[j])])


def encode(rs, keep):
    z = 0
    terms = []
    total = sum(2-len(k) for k in keep)
    for r, k in zip(rs, keep):
        arguments = []
        for x in "su":
            if x in k:
                arguments.append(x)
            else:
                arguments.append(proj("c", z, total))
                z += 1
        terms.append(bind(list(k), clause(r, arguments)))
    return bind(["c"], vector(terms))


def restore(u, keep):
    terms = []
    for j, k in enumerate(keep):
        values = [x if m == j else ident for m, l in enumerate(keep) for x in "su" if x not in l]
        terms.append(bind(["s", "u"], clause(proj(clause(u, [vector(values)]), j), list(k))))
    return terms


def eq(free, lhs, rhs):
    assert nf(parse(bind(free, lhs))) == nf(parse(bind(free, rhs)))
    counts["open comparisons"] += 1


def trial(source, expected, keep=("", "")):
    op = "(" + source + ")"
    probes_of(source)
    initial = extract(op, keep)
    passes = all(t is not None and not vars_at(t, list("usba")).intersection(set("su") - set(k))
                 for t, k in zip(initial, keep))
    assert expected == passes, (source, keep)
    if not passes:
        counts["failed pattern tests"] += 1
        return
    counts["passed pattern tests"] += 1
    raw = extract(op, ("su", "su"))
    defs = [bind(list("absu"), read(t, list("usba"))) for t in raw]
    new = [clause(d, ["a", "b"]) for d in defs]
    eq(["a", "b"], clause(op, [view(["a", "b"], ("su", "su"))]), view(new, ("su", "su")))
    rs = restore(encode(["a", "b"], keep), keep)
    for x, r in zip("ab", rs):
        eq(["a", "b"], r, bind(["s", "u"], clause(x, ["s", "u"])))
    lifted = encode([clause(d, restore("h", keep)) for d in defs], keep)
    # The packed operator must pass the unary test. Check the output
    # on the constant function whose value is the free variable b.
    raw = take(nf(parse(bind(["b"], clause(bind(["h"], lifted), ["(λw.b)"])))), "bc")
    assert raw is not None and "c" not in vars_at(raw, list("cb"))
    counts["constant specializations"] += 1


if __name__ == "__main__":
    for row in cases:
        trial(*row)
    trial(cases[3][0], True, ("", "s"))
    trial(cases[5][0], True, ("u", "u"))
    trial(cases[1][0], False, ("u", ""))
    op = "λg s.s (λu.(g (λp q.q)) (u s)) (λv.(g (λp q.p)) (v s))"
    trial(op, True)
    for n in range(1, 9):
        term = "h"
        for _ in range(n):
            term = "(" + op + ") " + term if term == "h" else "(" + op + ") (" + term + ")"
        # Expand just the chosen projection at each level. Under a
        # projection K_j the current s becomes K_j in the update u s.
        word = "u"
        for j in range(n):
            word = clause(word, [bind(["x", "y"], "xy"[j%2])])
        eq(["h", "u"], clause(proj("(" + term + ")", 0), ["u"]),
           clause(proj("h", n%2), [word]))
        counts["alternating projections"] += 1
    print(dict(counts))
