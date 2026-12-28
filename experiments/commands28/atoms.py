"""Independently recover the small unary clone on the three tested values."""


def v(w, z):
    if z == 'b':
        return 'b'
    if w == 'b' or z == 'd':
        return 'a'
    return 'd'


def pair(f, g):
    return ''.join(v(x, y) for x, y in zip(f, g, strict=True))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    x = "bad"
    b, a, d = (c * len(x) for c in x)
    current = {x, a, b, d}
    while True:
        enlarged = current | {pair(f, g) for f in current for g in current}
        if enlarged == current:
            break
        current = enlarged
    assert len(current) == 9
    assert current == {x, a, b, d, pair(b, x), pair(x, x),
                       pair(pair(x, x), pair(b, x)), pair(x, a), pair(d, pair(x, a))}
    for f in sorted(current):
        fixed = ''.join(y for y, z in zip(x, f, strict=True) if y == z)
        assert fixed
        print(f, fixed)


if __name__ == "__main__":
    main()
