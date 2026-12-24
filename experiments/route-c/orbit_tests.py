"""Attempt to break the row test with hidden arguments and rival payloads."""
from itertools import product
from algebra import call, code, head, p0, parse, term


def hostile():
    # F(v) = λx.v (λq.x). Infinite order alone allows v to decode.
    row = parse("λv x.v (λq.x)")
    e = term(code(p0))
    decoder = term(f"λp.{code(p0)} (p (λa.a))")
    hit = head((row, decoder), 1)
    hit = head(hit, 1, (0,))
    hit = head(hit, 1, (0, 1))
    assert hit == ((e, 0),)
    assert head(hit, 7, (0,)) == head(e, 6)
    # With an actual receiver the tag keeps the entire abstraction.
    stored = head(head((row, e), 1), 7, (0,))
    assert stored != head(e, 6)
    # A different row can lose an arbitrary input at an early step.
    erased = parse("λv.v (λt.t t t t)")
    assert head((erased, (e,)), 2) == e
    print("Two early hits, including a decoded variable, checked by both reducers")


def rival_payloads():
    # 0 means an internal argument. 1,...,r denote distinct variables.
    # -1 can contain all names but is neither internal nor a variable.
    # Targets indexed by j are W^j(d) with names 1,...,j, W^0(d) = d.
    # Keep ALL target depths reachable. Permit any hidden copy of any
    # available name anywhere, including in the innermost previous state.
    count = rescued = 0
    for r in range(1, 5):
        for n in range(7):
            for args in product(range(-1, r+1), repeat=n):
                available = set(range(1, r+1)) if -1 in args else set(args)
                arbitrary = {0}
                for j in range(1, r+1):
                    if j in available and j-1 in arbitrary:
                        arbitrary.add(j)
                possible = arbitrary.copy()
                for a in args:
                    # The designated C can disappear only as a product print.
                    # Then a rival position may supply ANY available target.
                    if a == 0 and 0 in possible:
                        possible = arbitrary.copy()
                        rescued += len(possible) > 1
                    elif a > 0 and a-1 in possible:
                        possible = {a}
                    else:
                        possible = set()
                if r in possible:
                    assert args[-r:] == tuple(range(1, r+1))
                count += 1
    assert rescued
    print(count, "argument lists,", rescued, "steps allowing a rival payload")


def propagation():
    checked = 0
    for n in range(1, 6):
        for rows in product(range(-1, n), repeat=n):
            # -1 is an independent infinite head, other entries are targets.
            known = set()
            for depth in range(1, n+1):
                known = {i for i, j in enumerate(rows) if j == -1 or j in known}
                for i in range(n):
                    j = i
                    for _ in range(depth):
                        if j == -1:
                            break
                        j = rows[j]
                    assert (i in known) == (j == -1)
            if len(known) < n:
                assert any(j in set(range(n)) - known for j in rows)
                for i in set(range(n)) - known:
                    assert rows[i] >= 0 and rows[i] not in known
            checked += 1
    print(checked, "dependency graphs through five rows")


if __name__ == "__main__":
    hostile()
    rival_payloads()
    propagation()
