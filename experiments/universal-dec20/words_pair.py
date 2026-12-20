"""Small independent checks for §10. One process, no packages.

The string model checks only action identities. The term model checks
local reduction alternatives for the two concrete pairs. It does not
decide convertibility, the action graph or the fixed point problem.
"""
from collections import Counter
from itertools import product

from one_history import I, K, beta, omega, spine, stats
from readers import is_app, is_lam
from replay import app
from towers import bind, d, x, p, q, reach, witness

results = Counter()


def weight(word):
    return word.count("f") - word.count("c")


def reduce_word(word, left):
    while "cff" in word:
        n = word.find("cff") if left else word.rfind("cff")
        word = word[:n] + "f" + word[n+3:]
    return word


def advance(letter, w):
    if letter == "f":
        return "f" + w
    if w.startswith("ff"):
        return w[1:]
    return "c" + w


def evaluate(word, arg):
    for letter in reversed(word):
        arg = advance(letter, arg)
    return arg


def strings(limit):
    for n in range(limit+1):
        for chars in product("cf", repeat=n):
            yield "".join(chars)


def check_words():
    # On normal strings, f and c are injections by explicit inverses.
    for w in strings(9):
        normal = reduce_word(w, True)
        assert reduce_word(w, False) == normal == evaluate(w, "")
        assert weight(normal) == weight(w)
        assert "cff" not in normal
        for op in "fc":
            v = advance(op, normal)
            assert "cff" not in v
            pred = v[1:] if op == "f" or v[0] == "c" else "f" + v
            assert pred == normal
            assert weight(v) - weight(normal) == weight(op)
            assert v[1:] == normal or normal[1:] == v
            results["edge orientations"] += 1
        assert evaluate("cff", normal) == evaluate("f", normal)
        # The height after each step is initially one plus the largest
        # deficit in a suffix. We test the simpler uniform margin too.
        need = 1 - min(weight(w[j:]) for j in range(len(w)+1))
        for n in (need, len(w)+1):
            assert evaluate(w, "f"*n + normal) == "f"*(n + weight(w)) + normal
            results["deep evaluations"] += 1
        results["balanced" if not weight(w) else "unbalanced"] += 1
        if w and not weight(w):
            for n in range(need+2):
                word = w + "f"*n
                end = evaluate(w, "f"*n)
                assert end == reduce_word(word, False)
                assert (end == "f"*n) == (n >= need)
                results["balanced thresholds"] += 1
            results["balanced nonempty"] += 1
        if weight(w) > 0:
            for n in range(5):
                out = evaluate(w, "f"*n)
                assert len(out) - len(out.lstrip("f")) >= n + weight(w)
                results["positive depth"] += 1
    assert evaluate("cf", "f") == "f" and evaluate("cf", "") != ""
    assert evaluate("fc", "f") != "f" and evaluate("fc", "ff") == "ff"


def failures():
    # On naturals plus a distinct fixed point -1. Check a finite segment
    # of each concrete formula, including the immediate counterexample.
    anchor = -1
    domain = tuple(range(-1, 14))
    add = lambda y: anchor if y == anchor else y + 1
    constant = lambda _: anchor
    drop = lambda y: anchor if y < 2 else y - 1
    ident = lambda y: y
    for f, c, good_f, good_c, law in (
            (constant, add, False, True, True),
            (add, drop, True, False, True),
            (ident, add, True, True, False)):
        assert len(set(map(f, domain))) == (len(domain) if good_f else 1)
        assert (len(set(map(c, domain))) == len(domain)) == good_c
        assert all(c(f(f(u))) == f(u) for u in domain) == law
        assert 0 not in set(map(c, domain))
        # Either a loop right at 0, or a visit to an anchor with a loop.
        assert f(0) == 0 or (anchor in (f(0), c(0)) and f(anchor) == anchor)
        results["missing hypothesis"] += 1


def terms():
    for c in (omega, app(omega, omega)):
        half = bind(d, x, app(c, spine(d, d, spine(d, d, x))))
        f = app(half, half)
        for raw in (I, K, omega, app(I, K), p, spine(q, p)):
            for count in range(1, 4):
                arg = raw
                for _ in range(count-1):
                    arg = app(f, arg)
                start = app(f, arg)
                target = app(f, start)
                assert beta(beta(start, (0,)), ()) == app(c, target)
                for end in reach(start, 4):
                    assert is_app(end)
                    op, payload = end
                    if op == c:
                        assert witness(target, payload, 8) is not None
                        results["after supply"] += 1
                    else:
                        assert op == f or is_lam(op)
                        assert witness(arg, payload, 8) is not None
                        results["before supply"] += 1
    assert omega != app(omega, omega)


if __name__ == "__main__":
    check_words()
    failures()
    terms()
    print(dict(sorted(results.items())), dict(stats))
