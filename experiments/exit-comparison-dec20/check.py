"""Checks on the two readings. No dependencies on the producer's code."""
from itertools import product

# Integers are de Bruijn indices. All insertion arguments at contraction sites
# used below have no external indices. Strings are free names.
def lam(t):
    return t,


def put(word, last):
    for letter in reversed(word):
        last = (letter, last)
    return last


def subst(t, u, depth=0):
    if isinstance(t, int):
        return u if t == depth else t - (t > depth)
    if isinstance(t, tuple):
        return tuple(subst(v, u, depth + (len(t) == 1)) for v in t)
    return t


def fire(t):
    (body,), u = t
    return subst(body, u)


def deeper(t, k, op):
    return op(t) if k == 0 else (t[0], deeper(t[1], k-1, op))


def depth(t):
    if not isinstance(t, tuple):
        return 0
    return max(i + depth(child) for i, child in enumerate(t))


delta = lam((0, 0))
H = (delta, delta)
half = lam(lam((H, ((1, 1), ((1, 1), 0)))))
G = (half, half)


def raw(word, last):
    return put([G if x == 'f' else H for x in word], last)


def expand(t):
    assert t[0] == G
    out = fire((fire(G), t[1]))
    assert out == raw("cff", t[1])
    return out


def norm(w):
    while "cff" in w:
        w = w.replace("cff", "f", 1)
    return w


def peak(w):
    h = high = 0
    for ch in w:
        h += 1 if ch == 'f' else -1
        high = max(h, high)
    return high


def tails():
    seen = 0
    for n in range(8):
        for letters in product('cf', repeat=n):
            s = ''.join(letters)
            if norm(s) != s or s.startswith('f'):
                continue
            b = s.count('c') - s.count('f')
            # Reverse a literal contraction sequence on s f^(b+1).
            seq, w = [], s + 'f'*(b+1)
            while 'cff' in w:
                seq.append(w.index('cff'))
                w = w.replace('cff', 'f', 1)
            assert w == 'f'
            for a, d in product(range(4), range(1, 5)):
                u, v, z = 'f'*a+s, 'f'*(a+d)+s, 'f'*(b+d)+s
                x = lam(raw(z, (0, 0)))
                t = (x, x)
                q = raw(v, t)
                # q -> f^d N by a single step inside T. q -> N by
                # expanding one f and following the recorded word script.
                left = deeper(q, len(v), fire)
                right = q
                for i in reversed(seq):
                    right = deeper(right, a+i, expand)
                assert right == raw(u+z, t)
                assert left == raw('f'*d, right)
                assert norm(u+z) == v and peak(v) == a+d
                assert peak(v) <= max(d-1, d*(depth(right)-2))
                seen += 1
    return seen


def machine(t):
    # Each visit stores its lexical parent in a table. Reconstruct the
    # terminal path only after the run, including jumps to old bindings.
    trail, stack, env, out, pos, parent = [], [], (), '', (), None
    for _ in range(20000):
        idx = len(trail)
        trail.append((parent, pos, len(out)))
        if isinstance(t, tuple) and len(t) == 2:
            stack.append((t[1], env, pos+(1,), idx))
            t, pos, parent = t[0], pos+(0,), idx
        elif isinstance(t, tuple):
            env = (stack.pop(),) + env
            t, pos, parent = t[0], pos+(0,), idx
        elif isinstance(t, int):
            t, env, pos, parent = env[t]
        elif t in ('f', 'c'):
            assert len(stack) == 1
            out += t
            t, env, pos, parent = stack.pop()
        else:
            assert t == 'a' and not stack
            pieces = []
            while parent is not None:
                prev, prefix, start = trail[parent]
                assert trail[idx][1][:-1] == prefix
                if trail[idx][1][-1] == 1:
                    pieces.append(out[start:trail[idx][2]])
                idx, parent = parent, prev
            assert ''.join(reversed(pieces)) == out
            return pos, list(reversed(pieces))
    raise AssertionError('UNKNOWN at fuel limit')


def layers(ops, last):
    # Bind the operand outside the repeated operator. It is entered by
    # lookup, even after a long block of outputs. Index 1 denotes the
    # distant operand, index 0 the repeated operator.
    for i, op in enumerate(ops):
        inside = put([0]*(i+1), 1)
        last = (lam((lam(inside), op)), last)
    return last


def matches():
    n = 0
    # Each D comes from recursively supplying one of the two inner Gs.
    words = ['cff']
    for _ in range(3):
        words += [w[:i]+'cff'+w[i+1:] for w in list(words)
                  for i, v in enumerate(w) if v == 'f']
    for w in sorted(set(words)):
        binder = lam(put(w, 0))
        concrete = lam(raw(w, 0))
        assert norm(w) == 'f'
        template = fire(G)
        # Reduce under the binder without touching its final variable.
        path, current = [], w
        while current != 'cff':
            path.append(current.index('cff'))
            current = current.replace('cff', 'f', 1)
        for i in reversed(path):
            template = lam(deeper(template[0], i, expand))
        assert template == concrete
        for bits in product(range(2), repeat=4):
            # This checks local readings of one raw tree, not that arbitrary
            # choices of these readings arise from a single p.
            x = ['f' if b else binder for b in bits]
            y = [binder if b else 'f' for b in bits]
            # Check the concrete tree is identical. The f input can reduce
            # to concrete, and the a input can reduce inside its mark.
            h = lam(raw('fcff', (0, 0)))
            t = (h, h)
            assert fire(t) == raw('fcff', t)
            def fill(obj, arg):
                if obj == 'a':
                    return arg
                if obj == 'f' or obj == binder:
                    return concrete
                if isinstance(obj, tuple):
                    return tuple(fill(part, arg) for part in obj)
                return obj
            assert fill(layers(x, 'a'), fire(t)) == layers([concrete]*4, raw('fcff', t))
            assert fill(layers(y, 'a'), raw('fcff', t)) == layers([concrete]*4, fire(t))
            pos, xs = machine(layers(x, 'a'))
            pos2, ys = machine(layers(y, put('fcff', 'a')))
            assert pos2[:len(pos)] == pos and len(pos2) > len(pos)
            assert len(xs) == 4 and len(ys) == 8
            assert all(norm(a) == norm(b) for a, b in zip(xs, ys))
            assert norm(''.join(ys[4:])) == 'ff'
            n += 1
    return n


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    print(tails(), 'literal joins')
    print(matches(), 'local paired readings')
