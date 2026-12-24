"""Finite falsification checks for route-c-windows. No language oracle."""
from itertools import product
from math import factorial

bits = (0, 1)


def step(f, x, n):
    for _ in range(n):
        x = f[x]
    return x


def power_test():
    cases = 0
    for n in range(1, 6):
        k = factorial(n)
        for f in product(range(n), repeat=n):
            for x in range(n):
                assert step(f, x, k) == step(f, x, 2*k)
                cases += 1
    # Taking the state count in place of the factorial fails.
    f = (1, 0, 2)
    assert step(f, 0, 3) != step(f, 0, 6)
    print(cases, "power comparisons and wrong-exponent control")


def encode(directive, raw):
    for n in range(len(directive), 0, -1):
        k, b = factorial(n), directive[n-1]
        raw = "".join("0"*(k*(1+b)) + "1"*(k*(1+int(a))) for a in raw)
    return raw


def decode(word, n):
    # Drop incomplete initial and final blocks. Preserve arbitrary phase.
    k = factorial(n)
    fields = []
    i = 1
    while i < len(word):
        if word[i-1:i+1] != "10":
            i += 1
            continue
        j = word.find("1", i)
        if j == -1:
            break
        h = word.find("0", j)
        if h == -1:
            break
        assert j-i in (k, 2*k) and h-j in (k, 2*k)
        fields.append(((j-i)//k-1, (h-j)//k-1))
        i = h
    assert fields
    assert len({b for b, _ in fields}) == 1
    return fields[0][0], "".join(str(a) for _, a in fields)


def blocks():
    cases = 0
    for directive in product(bits, repeat=3):
        text = encode(directive, "0101101")
        width = max(len(encode(directive, a)) for a in "01")
        for offset in range(0, width, 3):
            s = text[offset:]
            for n, b in enumerate(directive, 1):
                recovered, s = decode(s, n)
                assert recovered == b
            cases += 1
    print(cases, "decodings with shifted origins")


def automata():
    cases = 0
    for n in range(1, 4):
        for directive in product(bits, repeat=n):
            u, v = (encode(directive, a) for a in "01")
            assert max(len(u), len(v)) <= length_bound(n)
            for table in product(range(n), repeat=2*n):
                def run(q, word):
                    for a in word:
                        q = table[2*q+int(a)]
                    return q
                assert all(run(q, u) == run(q, v) for q in range(n))
                # Block boundary states repeat even if successive letters differ.
                q, states = 0, [0]
                for j in range(n):
                    q = run(q, (u, v)[j % 2])
                    states.append(q)
                assert len(set(states)) < len(states)
                cases += 1
    print(cases, "block actions")


def length_bound(n):
    size = 1
    for i in range(1, n+1):
        size *= 4*factorial(i)
    return size


def first(patterns, word):
    # Independent convention. End at the earliest hit.
    matches = [(word.index(p)+len(p), j) for j, p in enumerate(patterns) if p in word]
    return min(matches, default=None)


def execute(patterns, word):
    memory = ""
    for i, c in enumerate(word):
        memory = (memory+c)[-max(map(len, patterns)):]
        for j, p in enumerate(patterns):
            if memory.endswith(p):
                return i+1, j
    return None


def tests(e, m):
    return ["1"+"0"*((2*j+1)*2**e - 1)+"1" for j in range(m+1)]


def output(patterns, word):
    hit = execute(patterns, word)
    return None if hit is None else int(hit[1] != len(patterns)-1)


def collisions():
    checks = 0
    for e in range(4):
        for m in range(1, 9):
            patterns = tests(e, m)
            starts = [2**(e+1)*j for j in range(m+1)]
            boundary = starts[-1]+1
            dist = len(patterns[-1])-1
            for i, s in enumerate(starts):
                for t in starts[i+1:]:
                    end = s+dist
                    assert end >= boundary
                    def prefix(r):
                        return "0"*r + "1" + "0"*(boundary-r-1)
                    tail = "0"*(end-boundary) + "1"
                    assert output(patterns, prefix(s)+tail) == 0
                    assert output(patterns, prefix(t)+tail) == 1
                    checks += 1
    print(checks, "pairwise distinctions after a shared boundary")


def truncated():
    checks = 0
    for e, m in ((0, 1), (0, 2), (1, 1)):
        patterns = tests(e, m)
        depth = len(patterns[-1])
        def solve(memory, word):
            for c in word:
                t = memory+c
                if any(t.endswith(p) for p in patterns):
                    return int(not t.endswith(patterns[-1]))
                memory = t[-(depth-1):]
            return 0
        for k in range(depth):
            for v in product("01", repeat=k):
                for bits_in in product("01", repeat=depth+1):
                    word, memory = "".join(bits_in), "".join(v)
                    if solve(memory, word) != solve(memory, word[:-1]):
                        assert any(word.endswith(p) for p in patterns)
                    checks += 1
    print(checks, "truncations with arbitrary initial memory")


def flags():
    cases = changes = shifts = 0
    for e in range(4):
        patterns = tests(e, 1)
        for n in range(1, 12):
            for letters in product("01", repeat=n):
                word = "".join(letters)
                hit = first(patterns, word)
                assert hit == execute(patterns, word)
                skip = execute(patterns, word[1:])
                skip = None if skip is None else (skip[0]+1, skip[1])
                if hit != skip:
                    # Only a marker at the very first symbol can matter.
                    assert any(word.startswith(p) for p in patterns)
                    changes += 1
                cases += 1
        # With three ones the same word gives opposite exits.
        both = patterns[0] + patterns[1][1:]
        assert both.count("1") == 3
        assert output(patterns, both) == 1
        assert output(patterns, both[1:]) == 0
        for j in range(1, 18):
            shifted = "0"*(j-1) + both
            for i in range(j):
                assert output(patterns, shifted[i:]) == 1
                assert output(patterns, shifted[j:]) == 0
                shifts += 1
        for i in range(8):
            for j, marker in enumerate(patterns):
                w = "0"*i + marker + "0"*4
                assert execute(patterns, w) == (i+len(marker), j)
            # Two different suffixes start after the same blank prefix.
            l, r = ("0"*i + p + "0"*(7+len(patterns[-1])-len(p)) for p in patterns)
            assert len(l) == len(r) and l[-7:] == r[-7:]
            assert execute(patterns, l)[1] != execute(patterns, r)[1]
    # If one exit is used instead, the constant solution always works.
    assert changes
    print(shifts, "unequal forward shifts")
    print(cases, "window comparisons,", changes, "changes on dropping first bit")


if __name__ == "__main__":
    power_test()
    blocks()
    automata()
    flags()
    collisions()
    truncated()
