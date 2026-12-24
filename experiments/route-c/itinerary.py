"""Test the depth constraints on an abstract tree, not lambda realizability."""
from itertools import product
from random import Random


class Routes:
    def __init__(self, k):
        self.k = k
        self.m = k - 1
        self.d = 12 * k
        self.h = self.d + self.m
        self.jump = "1" + "0" * self.m
        self.word = "0" * k + self.jump

    def step(self, state, letter):
        if letter != "0":
            # R: M old moves to X. T: M old moves to S.
            return (self.m, "X" if letter in "134" else "S")
        n, end = state
        return (max(0, n - 1), end)

    def depth(self, state, text, uncapped=False):
        # text followed by W forever, aligned at X. Sentinels are used
        # only for the bounded look-ahead, never to test infinite equality.
        trace = []
        for c in text:
            trace.append(state)
            state = self.step(state, c)
        assert state == (0, "X")
        value, k, period = self.d, self.k, len(self.word)
        pad = text + self.word * 4
        exact = {len(text)}
        spare = False
        for i in reversed(range(len(text))):
            if i + period in exact and pad.startswith(self.word, i):
                exact.add(i)
            price = 1
            if text[i] in "34" and pad.startswith("0"*self.m, i+1) and i+k in exact:
                spare = True
            if not spare and trace[i] == (0, "X") and text[i] == "0":
                q = pad.find("1", i, i + k + 1)
                if q > i and pad[i:q] == "0" * (q - i) and pad.startswith(self.jump, q):
                    j = q + k
                    if j in exact:
                        price = -1
                    elif uncapped or not pad.startswith(self.word * 2, j):
                        price = 3
            value += price
        return value

    def check_gaps(self, state, length):
        # Every divergent pair has a first split. The least depths of the
        # two child cones suffice, independently of the price formulas.
        minima = {}
        cases = 0
        for letters in product("0123", repeat=length):
            text = "".join(letters) + self.jump
            val = self.depth(state, text)
            assert self.depth(state, text + self.word) == val
            assert val >= self.d
            if state == (0, "P"):
                assert val >= len(text) - len(text.lstrip("0")) + 1 + self.h
            for i in range(length):
                prefix, child = text[:i], text[i]
                group = minima.setdefault(prefix, {})
                group[child] = min(val, group.get(child, val))
            cases += 1
        for prefix, group in minima.items():
            self.check_children(len(prefix), group)
        return cases

    def check_children(self, i, group):
        for child, val in group.items():
            if val <= i:
                assert all(d >= i + self.h + 1 for c, d in group.items() if c != child)

    def late(self):
        # Map P's old ray to W^infinity, swapping 0 with the prescribed
        # letter until (and including) the first departure.
        n = len(self.word)
        checks = 0
        for cycles in (0, 1, 2, 3, 6, 7, 12, 24):
            for offset in sorted({0, self.k - 1, self.k, self.k + 1, n - 1}):
                i = cycles * n + offset
                prefix = (self.word * (cycles + 1))[:i]
                x, p = (0, "X"), (0, "P")
                main = self.word[offset]
                group = {main: self.d}
                for exit_letter, extra in product("12", ["", "0", "0"*self.k, "2"]):
                    tail = extra + self.jump
                    rival = prefix + ("0" if exit_letter == main else exit_letter) + tail
                    before = "0"*i + exit_letter + tail
                    c = rival[i]
                    v = self.depth(x, rival)
                    group[c] = min(v, group.get(c, v))
                    assert abs(self.depth(p, before) - v) <= 20 * self.k
                    checks += 1
                self.check_children(i, group)
        # The unbounded charge would accumulate at every earlier block.
        prefix = self.word * 24
        trial = prefix + "2" + self.jump
        before = "0"*len(prefix) + "2" + self.jump
        assert self.depth((0, "X"), trial, True) - self.depth((0, "P"), before) > 20*self.k
        # The ordinary letter 1 also goes to X but cannot always supply
        # the cheap split after a long canonical prefix.
        assert self.depth((0, "X"), prefix + self.jump) > len(prefix) + 1 + self.h
        assert self.depth((0, "X"), prefix + "3" + "0"*self.m) == len(prefix) + 1 + self.h
        return checks

    def mixed(self, rng):
        # Exercise both gap directions after a noncanonical initial segment.
        x = (0, "X")
        for _ in range(200):
            path = "".join(rng.choices(["0", "2", "3", self.word, self.jump, "001"],
                                       k=10)) + self.jump
            full = path + self.word * 20
            i = rng.randrange(len(path), len(full))
            other = full[:i] + ("0" if full[i] == "1" else "1")
            other += rng.choice(["", "0", "00", self.word]) + self.jump
            self.check_children(i, {0: self.depth(x, path), 1: self.depth(x, other)})
            for letter in "34":
                split = full[:i] + letter + "0"*self.m
                assert self.depth(x, split) == i + 1 + self.h

    def returns(self):
        x = (0, "X")
        for n in (1, 2, 5, 12):
            shift = self.word * n
            assert self.depth(x, shift) == self.d
            for j in (2, 7, 15):
                # First deviation after j complete cycles. On the same
                # perturbation each shifted copy contributes exactly 2k.
                rival = self.word * j + "2" + self.jump
                for i in range(n):
                    p = self.word * i + rival
                    assert self.depth(x, self.word + p) - self.depth(x, p) == 2*self.k
                assert self.depth(x, shift + rival) - self.depth(x, rival) == len(shift)


if __name__ == "__main__":
    small = Routes(2)
    num = sum(small.check_gaps(st, 7) for st in
              [(0, "X"), (0, "S"), (0, "P"), (1, "X"), (1, "S")])
    count = 0
    for k in (2, 3, 21, 22, 48):
        t = Routes(k)
        assert t.depth((0, "X"), t.word) == t.d
        assert t.depth((t.m, "X"), "0"*t.m) == t.h
        assert t.depth((0, "S"), t.jump) == t.h + 1
        t.returns()
        count += t.late()
    print(num, "finite-prefix checks and", count, "late departures passed")
    rng = Random(789)
    for k in (2, 4, 21):
        Routes(k).mixed(rng)
    print("600 mixed-prefix checks passed")
    print("60 simultaneous return tests passed")
    print("uncapped price fails the comparison bound at 24 cycles")
