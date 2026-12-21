"""Finite challenge game for the promise reduction. No beta oracle."""
from itertools import product

from algebra import head, parse

OUT = -1


def play(merged, values, evidence, *, allow_empty=False, skip=False):
    """Use 0 for the class of the first tag after any collisions.

    Each entry of evidence gives a possible ordering of three streams:
    0 = equality wins, 1 = challenge wins, 2 = neither ever answers.
    Stop-on-merger timing is encoded by a cut after any prefix.
    """
    assert len(values) == len(evidence)
    last = -1
    for i, (value, event) in enumerate(zip(values, evidence)):
        if event == 0:
            if value == OUT:  # no valid equality proof
                return None
        elif event == 1:
            if value != 0:  # every actual grant forces x = S
                return None
            last = i
        else:
            if value != OUT:
                return None  # a proof must eventually arrive
            if merged:
                break  # collision will end this wait
            if skip:
                continue  # deliberately broken protocol
            # This would be a final wait on exactly the promised fresh case.
            assert OUT not in values[:i]
            return None
    if merged:
        if last == -1:
            return "empty merger" if allow_empty else None
        # The challenge succeeded at the final grant in the forbidden case.
        assert evidence[last] == 1 and values[last] == 0
        assert OUT not in values[:last]
        return None
    if OUT in values:
        return "missed"
    return "covered"


def check_game():
    checked = 0
    for k in (2, 3, 4):
        for merged in (False, True):
            alphabet = [OUT] + list(range(k-int(merged)))
            for n in range(5):
                for values in product(alphabet, repeat=n):
                    for choices in product(range(3), repeat=n):
                        result = play(merged, values, choices)
                        assert result is None or (
                            not merged and set(values) <= set(range(k))
                            and result == "covered")
                        checked += 1
    assert play(True, (), (), allow_empty=True) == "empty merger"
    assert play(False, (0, OUT, 0), (0, 2, 1), skip=True) == "missed"
    assert play(False, (0, 1, 0), (1, 0, 1)) == "covered"
    print(checked, "prefixes and orderings; both broken controls detected")


def transcript():
    # Up through each challenge the same evidence can be supplied under
    # either promise. In particular there is no final grant timestamp yet.
    previous = ((0, 3), (2, 7))
    candidate, start = 5, 11
    for delay in (1, 2, 7, 100):
        good = previous
        bad = previous + ((candidate, start + delay),)
        assert tuple(p for p in bad if p[1] < start) == good
        assert len(bad) == len(good) + 1
    print("clock gap checked; exact final grant count discloses the case")


def links():
    # Literal C021 stage with e,s,d,index left as parameters.
    u = "(λx h.h (x x h))"
    a = "(λf g x w v.f x (a (e x)) ((f (s x) w (g (s x))) v))"
    b = "(λf g x.f (s x) (a (e (d x))) (g (s x)) (g x))"

    def front(arg):
        return f"({u} {u} (λr.{a} r {arg}))"

    g = f"({u} {u} (λl.{b} {front('l')} l))"
    f = front(g)

    def stage(index, payload):
        return parse(f"λe s d z a.{f} {index} (a {payload}) ({g} {index})")

    for depth in range(5):
        index = "z"
        for _ in range(depth):
            index = f"(s {index})"
        src = stage(index, f"(e {index})")
        dst = stage(index, f"(e (d {index}))")
        prefix = (0,)*5
        assert head(src, 6, prefix+(1,)) == head(dst, 8, prefix)
        assert head(src, 6, prefix+(1,)) != head(src, 8, prefix)
    print("5 open C021 block joins; wrong forward inputs distinguished")


if __name__ == "__main__":
    links()
    check_game()
    transcript()
