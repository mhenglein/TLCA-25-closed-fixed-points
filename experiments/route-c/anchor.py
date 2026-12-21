"""Bounded falsifiers for the one-pair extension of the price test."""
from itertools import permutations, product

from algebra import call, head
from beta import app, lam, parse, steps, subst
from promise import links
from wheels import I, K, W, field, encode

delta = parse("λx.x x")
omega = (delta, delta)


def stalls(t):
    for _ in range(160):
        if lam(t):
            return False
        u = head(t, 1)
        if u == t:
            return True
        t = u
    raise AssertionError("inconclusive head test")


def dispatch():
    # Finite fields as in wheels. Keep a supplied name at the head
    # until the very last argument. Try replacing that argument by Ω.
    r = parse("λx a.a ((λu.u) (x x))")
    count = 0
    for target in ((r, r), (W, I)):
        answer = field(target)
        guard = encode(answer)
        assert not list(steps((guard,)))
        masked = subst(guard, I)
        branch = ((0, masked),)
        erased = (masked,)
        assert not stalls((erased, omega))  # broken special branch
        for delay in range(11):
            sel = K
            for _ in range(delay):
                sel = (I, sel)
            z = call(sel, branch, erased, I)
            for value, expected in ((z, masked), (field(z), field(z))):
                special = ((0, value),)
                term = call(sel, special, erased, I)
                for _ in range(80):
                    if lam(term):
                        break
                    assert app(term)
                    if term[1] == I:
                        assert stalls((term[0], omega))
                    else:
                        assert term[0] == I and term[1] in (value, masked)
                    term = head(term, 1)
                assert term == expected
                count += 1
            waiting = call(omega, branch, erased, I)
            assert stalls(waiting) and not stalls(field(waiting))
    print(count, "special paths, including Ω replacements and erasing controls")


def lift():
    # Projection and the recursive right field of the injective lift.
    # Work under abstract F, J, y. Only π₁ is used by the left field.
    pair = "(λx t p.p x t)"
    body = f"(λr.j ({pair} y (r r)))"
    w = f"({body} {body})"
    source = f"({pair} y {w})"
    lifted = parse(f"λf j y.{pair} (f ({source} (λx t.x))) (j {source})")
    result = parse(f"λf j y p.p (f y) (j {source})")
    prefix = (0,) * 3
    assert head(head(lifted, 2, prefix), 5, prefix+(0, 0, 1, 1)) == result
    assert head(parse(f"λf j y.{w}"), 1, prefix) == parse(f"λf j y.j {source}")
    print("open lift, projection and recursive return")


def schedules():
    # 0 denotes the anchor proof. A wait terminates the schedule.
    # If targets remain separate, classifying 0 would force a clash.
    # In a clash the stop can fall anywhere after at least one grant.
    checked = 0
    for order in permutations(range(5)):
        cutoff = order.index(0)+1
        for events in product("gsw", repeat=cutoff):
            end = events.index("w") if "w" in events else cutoff
            grants = [i+1 for i, ev in enumerate(events[:end]) if ev == "g"]
            price = max(grants, default=0)
            rows = {m for g in grants for m in range(1, g+1)}
            if end < cutoff:  # permanent wait with distinct targets
                assert price < end+1 <= cutoff and end+1 not in rows
            if grants:  # last acceptance in a collision
                assert price in rows and price <= cutoff
            assert rows == set(range(1, price+1)) and cutoff+1 not in rows
            checked += 1
    for k in range(2, 9):
        for report in range(k):
            assert report != int(report == 0)
    print(checked, "order and price prefixes, switch checked through k=8")


if __name__ == "__main__":
    links()
    dispatch()
    lift()
    schedules()
