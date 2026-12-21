"""An abstract display tree, not a lambda evaluator. Python 3.12."""
from random import Random

# Words are sparse maps from field index to signed pairs. Trailing zeros implicit.
N, M, K, L = 96, 106, 148, 256
D = 12 * L
H = D + M
ZERO, ONE, MINUS = (0, 0), (1, 0), (-1, 0)
assert L == K + M + 2 and H == D + N + 10


def size(x):
    return 1 + max(x, default=-1)


def shift(x, n):
    return {i + n: v for i, v in x.items() if i + n >= 0}


def enabled(z):
    return z[0] == 1 and 0 <= z[1] <= 4


def depth(x, mode="X", interpolate=True):
    # Recurse on suffixes, memoizing repeated calls in one evaluation.
    from functools import cache

    @cache
    def cost(word, state):
        if not word:
            return dict(X=D, P=0, R=H, f=D-K-1)[state]
        j, z = word[0]
        u = {i-j-1: v for i, v in word[1:]}

        def read(v, kind):
            return cost(tuple(sorted(v.items())), kind)

        if state == "R" and j >= M:
            return M + read(shift(dict(word), -M), "X")
        if state == "f" and j == 0 and z == MINUS:
            return 1 + read(u, "f")
        if state == "X" and j > K:
            return K+1 + read(shift(dict(word), -K-1), "f")
        if state != "X" or not enabled(z) or j == 0:
            return j+1 + read(u, "R")

        start = carry(u, -1) if j < K and interpolate else u
        g = (read(start, "P") if start else D-K-1) if z == ONE else read(start, "R")
        if j == K:
            return K+1+g
        finish = read(u, "R")
        return j+1 + ((K-j)*finish + j*g)//K

    return cost(tuple(sorted(x.items())), mode)


def add(x, i, channel, value):
    z = list(x.get(i, ZERO))
    z[channel] += value
    if any(z):
        x[i] = tuple(z)
    else:
        x.pop(i, None)


def letter(i):
    # The first mark has its own colour. Each later mark starts a gap
    # whose length and colour recover its absolute position.
    p = 1 << (i.bit_length() - 1)
    if i == 1:
        return 1
    if i == p:
        return 2
    return 3 if i == p + p//2 else 4


def carry(u, direction=1):
    y = dict(u)
    # Cells 1,2,... lie L,2L,... sites after the leading letter.
    def cell(i):
        return u.get(i*L-1, ZERO)

    if cell(1) == ZERO:
        n = 0
    else:
        marks = []
        i = 1
        while len(marks) < 2:
            a, b = cell(i)
            if a or not 1 <= b <= 4:
                return y
            if b != 4:
                marks.append((i, b))
            i += 1
        (i, b), (j, _) = marks
        n = (j-i) * b - i + 1
        if n < 1 or n+1 > len(u):
            return y
        if any(cell(r+1) != (0, letter(n+r)) for r in range(n+1)):
            return y
    for j in (1, 2):
        target = (n+1+j)*L-1
        original = u if direction == 1 else y
        if all(not a and abs(b) <= 4 for i, (a, b) in original.items() if i < target):
            add(y, target, 1, direction*letter(2*n+j))
    return y


def update(x, direction=1):
    y = dict(x)
    first = min(x, default=K+1)
    if first >= K:
        add(y, K, 0, direction)
    elif first == K-1 and enabled(x[first]):
        y = {first: x[first]} | shift(carry(shift(x, -K), direction), K)
    return y


def old(x):
    assert 0 not in x
    return update(shift(x, -1))


def check_step(x):
    y = old(x)
    assert shift(update(y, -1), 1) == x
    assert abs(depth(x) - depth(y) - 1) <= 32
    assert D-K-1-3*L+size(x) <= depth(x) <= H+size(x)+3*L
    return y


def check_charts():
    rng = Random(151)
    for it in range(300):
        x = {}
        for _ in range(rng.randrange(9)):
            x[rng.randrange(1, 5*L)] = rng.choice([ONE, MINUS, (1, 2)])
        if it % 2:
            x[K] = ONE
            x = {i: z for i, z in x.items() if i >= K}
        y = check_step(x)
        n = depth(x) + rng.randrange(20)
        u = {0: rng.choice([ONE, MINUS]), rng.randrange(1, K+2): ONE}
        z = x | shift(u, n)
        assert depth(z) == n + depth(u, "P")
        assert old(z) == y | shift(u, n-1)
        assert depth(old(z)) == depth(z)-1
    print("300 late departures, including inverse and depth checks")


def boundaries():
    count = 0
    for z in [MINUS, ONE, (0, 1), (1, 1)]:
        for j in [1, M-1, M, M+1, K-1, K, K+1, K+2, K+3]:
            for v in [{}, {0: MINUS}, {K: ONE}, {M: MINUS}, {0: MINUS, 1: MINUS, 2: ONE}]:
                check_step({j: z} | shift(v, j+1))
                count += 1
    bad = {K: ONE}
    assert abs(depth(bad, interpolate=False) - depth(old(bad), interpolate=False)-1) > 32
    check_step(bad)
    x = {}
    for _ in range(K+1):
        x = check_step(x)
    assert x[0] == ONE and max(x) == 3*L
    print(count, "boundary cases and the first exit from the minimum")


def escape():
    # Compare each completed block with independent operations on whole registers.
    x = {}
    for run in range(24):
        assert size(x) == (K+2 + (run+1)*L if run else 0)
        for _ in range(K+1):
            x = old(x)
        assert x[0] == (1, letter(run-1) if run > 1 else 0)
        assert all(i == 0 or i > M for i in x)
        x = shift(x, -1-M)
        target = {K+1+i*L: (0, letter(run+i)) for i in range(run+3) if run+i}
        assert x == target
        assert depth(x) == H + size(x)
    print("24 growing transfers, final depth", depth(x))


def masks():
    # Independently check all comparable pairs in a bounded window.
    words = [tuple(letter(i) for i in range(n, 2*n+1)) for n in range(1, 129)]
    for i, w in enumerate(words):
        assert all(v[:len(w)] != w for v in words[i+1:])
        u = {(j+1)*L-1: (0, b) for j, b in enumerate(w)}
        for offset in range(3):
            sample = u | {L*(len(w)+offset)+1: ONE}
            assert carry(carry(sample), -1) == sample
            check_step({K: ONE} | shift(sample, K+1))
        big = u | {(len(w)+1)*L-1: (0, 1000000), (len(w)+2)*L: ONE}
        assert carry(carry(big), -1) == big
        assert depth({K: ONE} | shift(big, K+1)) == K+1+(len(w)+1)*L+depth({L: ONE}, "R")
    print("8128 prefix comparisons and 384 register boundary checks")


if __name__ == "__main__":
    boundaries()
    masks()
    check_charts()
    escape()
