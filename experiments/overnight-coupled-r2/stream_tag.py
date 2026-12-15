"""Small stream, moving-tag and masking controls for §§25–29. Use python3 -B."""
from check import (ap, counts, fields, fst, i, ident, k, k2, normal, omega, pair,
                   parse, snd, spine, step, sub)
from shared_gate import enter, label, variant, verify
from single_gate import root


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

    # Both parameters free. The new list input changes before
    # repeating. There is no syntactic return of the register.
    generic = call(1, 0)
    next_call = call(1, front(0))
    assert enter(generic, 5) == layer(next_call)
    assert sub(generic, front(0)) == call(0, front(0))
    assert sub(generic, tags[0]) != sub(generic, tags[1])
    counts["open transitions"] += 1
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


def masks():
    """Test a mask in a discarded generator, away from the selected input."""
    d = step(ap(variant(), i))
    protected = ap(step(ap(d, d)), i)
    om = parse(omega)
    for side in (fst, snd):
        field = label(ident, "x", side, "discard").replace(" v ", " (v a) ")
        maker = parse(f"λv x.{field}")
        # v supplies a binder at I and K. The masked version still has
        # the applied shape Omega a at the same place, under binder a.
        labels = [enter(ap(maker, v, protected), 2) for v in (i, om, k)]
        assert len(set(labels)) == 3
        stops = []
        for j, lab in enumerate(labels):
            if j != 1:
                spot = ap((i, om, k)[j], 5)  # a under f g t y z
                hits = []
                def change(t):
                    if t == spot:
                        hits.append(t)
                        return step(t)
                    if t == protected or isinstance(t, int):
                        return t
                    return tuple(change(u) for u in t)
                lab = change(lab)
                assert lab != labels[j] and len(hits) == 1
                counts["absorbed calls"] += 1
            out, print_value = root(lab)
            assert print_value == k
            item = spine(out)[1][-1][0]
            assert spine(item)[1][3] == (0, protected)
            for _ in range(2):
                out = enter(item, 5)
                item = spine(out)[1][-1][0]
                assert spine(item)[1][3] == (0, protected)
                counts["frozen payloads"] += 1
            stops.append(out)
        assert len(set(stops)) == 1
    # Masking the whole selected position gives an unsolvable input,
    # which is why the theorem has a predecessor condition.
    changed = parse(f"λx.{label(ident, 'x', fst)}")
    wrong, _ = root(step(ap(changed, om)))
    assert spine(spine(wrong)[1][-1][0])[1][3] == (0, om)
    counts["failed live changes"] += 1


if __name__ == "__main__":
    verify()  # Unchanged visible lists and ordinary/diagonal probes.
    stream_checks()
    masks()
    print("PASS", dict(sorted(counts.items())))
