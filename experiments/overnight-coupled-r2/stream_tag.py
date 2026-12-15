"""Small stream and moving-tag controls for §§25–26. Use python3 -B."""
from check import (ap, counts, fields, fst, i, ident, k, k2, normal, pair,
                   parse, snd, spine, step)
from shared_gate import enter, label, variant, verify


def stream_checks():
    # Literal F x with the outer beta step already performed.
    left, right = (label(ident, "x", side) for side in (fst, snd))
    f = parse(f"λx h.h {left} {right}")
    u = parse(f"λr x h.h x (r r (λh.h {left} {right}))")
    d = step(ap(variant(), i))
    p = ap(i, d, d, i)

    def layer(x):
        return step(ap(f, x))

    def stream(x):
        return ap(u, u, x)

    def front(x):
        return pair(p, x)

    # One changed input in the normal pending code.
    syntax = ("λd r b t q h.h " +
              " ".join(label("q", "(q r r b (λj.j (q d d q) t) q)", side)
                       for side in (fst, snd)))
    half = step(ap(parse(syntax), d))
    assert normal(d) and normal(half)
    tags = [stream(p)]
    for _ in range(4):
        tags.append(front(tags[-1]))

    def call(b, t):
        return ap(i, half, half, b, t, i)

    for b in (k, k2):
        for current, following in zip(tags, tags[1:]):
            z = call(b, current)
            for n in range(5, 0, -1):
                head, args = spine(z)
                assert len(args) == n
                if n == 1:
                    assert len(spine(spine(head[0][0])[1][0][0])[1]) == 6
                z = step(z)
            assert z == layer(call(b, following))
            counts["stream calls"] += 1

    assert enter(stream(p), 2) == pair(p, stream(layer(p)))
    # For the stream reads use a fixed small entry below each power to keep
    # them small. No reductions inside a head entry are needed.
    base = i
    for shift in range(4):
        t = stream(base)
        for _ in range(shift):
            t = pair(base, t)
        expected = base
        for j in range(4):
            item, t = fields(t)
            assert item == expected
            if j >= shift:
                expected = layer(expected)
            counts["stream entries"] += 1
    # Genuine distinction of the compared stops is only a syntax check.
    assert front(stream(p)) != stream(p)
    assert front(stream(p)) != pair(p, stream(layer(p)))
    counts["different stops"] += 1


if __name__ == "__main__":
    verify()  # Unchanged visible lists and ordinary/diagonal probes.
    stream_checks()
    print("PASS", dict(sorted(counts.items())))
