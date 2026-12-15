"""Can two separate substitutions expose a common prefix hidden by two loops?"""
from beta import app, parse, subst
from check import terms
from clocks import check_round, dev
from phases import contains
from probe import I, OMEGA


def inert(t):
    while app(t):
        if t == OMEGA:
            return True
        t = t[0]
    return False


def related(left, right, base):
    if inert(base) and (inert(left) or inert(right)):
        return True
    if isinstance(base, int):
        return left == right == base
    return (isinstance(left, tuple) and isinstance(right, tuple)
            and len(left) == len(right) == len(base)
            and all(related(*args) for args in zip(left, right, base)))


def fill(body, a, b):
    # Arguments are closed. Index 0 is a and index 1 is b outside binders.
    return subst(subst(body, a), b)


def check():
    total = count = 0
    k = parse("λp q.p")
    for n in range(1, 9):
        for body in terms(n, 2):
            total += 1
            row = (fill(body, I, OMEGA), fill(body, OMEGA, k),
                   fill(body, OMEGA, OMEGA))
            for j in range(5):
                assert related(*row), (body, j, row)
                count += 1
                if j < 4:
                    develop = check_round if n <= 5 else dev
                    row = tuple(develop(t) for t in row)
    print(total, "open terms,", count, "triples checked at rounds 0 to 4")
    # Arbitrarily located observations have no such intersection law.
    pair = parse("λb a u.u a b")[0][0]
    assert contains(fill(pair, k, OMEGA), k) and contains(fill(pair, OMEGA, k), k)
    assert not contains(fill(pair, OMEGA, OMEGA), k)
    # If the 'bottom' can consume an argument, even head intersection fails.
    # λa b.a true b, with true for the active input and false for the others.
    false = parse("λp q.q")
    def value(a, b):
        t = (a, k), b
        return check_round(check_round(t))
    assert value(k, false) == value(false, k) == k
    assert value(false, false) == false
    print("unlocated occurrences and an active default break the hypotheses")


if __name__ == "__main__":
    check()
