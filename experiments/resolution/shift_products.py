"""Finite free-word checks for notes/resolution/shift-products.md. No sampling."""
from itertools import combinations, product
from collections import Counter


def tree(start, end, copies=2):
    word = b""
    for label in reversed(range(start, end)):
        word = word * copies + bytes([label]) + word * copies
    return word


def length(depth):
    return (4**depth - 1) // 3


def by_positions(start, end):
    """Enumerate addresses in increasing depth, writing at the inorder position."""
    depth = end - start
    word = bytearray([255]) * length(depth)
    for k in range(depth):
        for addr in product(range(4), repeat=k):
            pos = 2 * length(depth - k - 1)
            for i, digit in enumerate(addr):
                pos += digit * length(depth - i - 1) + (digit >= 2)
            assert word[pos] == 255
            word[pos] = start + k
    assert 255 not in word
    return bytes(word)


def factor_test(grid, i, letter):
    """Remove a list of words for increasing cuts from the two ends separately."""
    later = range(i + 1, len(grid))
    for k in range(len(later) + 1):
        for chain in combinations(later, k):
            front = b"".join(grid[j] for j in chain)
            back = b"".join(grid[j] for j in reversed(chain))
            x = grid[i]
            assert x.startswith(front) and x.endswith(back)
            # Two products of the same arity. The terminal factor is the empty word.
            left = [letter, *(grid[j] for j in chain)]
            right = [*(grid[j] for j in chain), b""]
            assert len(left) == len(right)
            p, q = x[len(front):], x[:len(x) - len(back)]
            assert b"".join(left) + p == letter + x
            assert b"".join(right) + p == x
            assert q + b"".join(reversed(left)) == x + letter
            assert q + b"".join(reversed(right)) == x
            yield 1


def run(bound):
    rows = refinements = shifts = chains = 0
    for n in range(1, bound + 1):
        g = [tree(i, n) for i in range(n + 1)]
        for i, row in enumerate(g):
            assert row == by_positions(i, n)
            assert Counter(row) == Counter({j: 4 ** (j - i) for j in range(i, n)})
            rows += 1
            if i < n:
                # The first factor can be any earlier term on the path.
                chains += sum(factor_test(g, i, b"\xfe"))
            pad = bytes(min(t + i, n) for t in g[0])
            assert pad.replace(bytes([n]), b"") == row
            if i:
                assert all(0 <= v - u <= 1 for u, v in zip(prev, pad, strict=True))
                shifts += 1
            prev = pad
        for m in range(2, n + 1):
            if n % m:
                continue
            coarse = n // m
            subst = []
            for i in range(coarse):
                row, side = g[m*i], 2 * g[m*(i+1)]
                core = row[len(side):len(row) - len(side)]
                assert side + core + side == row and m*i in core
                subst.append(core)
            for i in range(coarse + 1):
                assert b"".join(subst[t] for t in tree(i, coarse)) == g[m*i]
                refinements += 1

    # A missing second copy breaks the consecutive prefix condition.
    bad = [tree(i, 3, 1) for i in range(3)]
    assert not bad[0].startswith(bad[1] + bad[2])
    assert not bad[0].endswith(bad[2] + bad[1])
    print(f"PASS bound={bound} rows={rows} refinements={refinements} "
          f"adjacent={shifts} chains={chains} negative_controls=2")


if __name__ == "__main__":
    run(10)
