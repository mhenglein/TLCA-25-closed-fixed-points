"""One ordinary step at a time through the changed first address.

These trials use stub workers producing normal codes. They check neither
the recursive worker nor universal coverage. See the accompanying proof.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from discount import A, L, V, apps, I, PI, AR, BR, box, un, tr, pack
from raw_tag_control import shift
from tag_replay import apply, verified_children
from tagmotion import step, half, OMEGA

CLEAN = L(L(A(V(1), V(0))))
INK = L(L(A(L(A(V(2), V(0))), V(0))))
INC = L(L(L(A(V(0), V(2)))))
INCR = L(A(tr(INC), box(V(0))))
D = L(PI)


def tick(x):
    return L(L(A(un(V(0)), shift(x, 2))))


FORWARD = L(tick(apps(V(0), tr(PI), box(INCR))))


def make_print(y):
    # A worker returning the same syntax, with one extra ignored argument.
    worker = L(L(L(pack(y))))
    job = L(apps(tr(worker), box(V(0)), box(AR), box(BR)))
    return L(apps(V(0), CLEAN, box(job)))


def head(t):
    if not isinstance(t, A):
        return None
    if isinstance(t.f, L):
        return apply(t.f.b, t.x)
    q = head(t.f)
    return A(q, t.x) if q is not None else None


def follow(t, target, fn, bound=200):
    for n in range(bound + 1):
        if t == target:
            return n
        assert n < bound, "UNKNOWN at step cap"
        s = fn(t)
        assert s is not None and s in verified_children(t), "path failed"
        t = s
    raise AssertionError("UNKNOWN")


def marker_check():
    assert not verified_children(CLEAN)
    assert verified_children(INK) == {CLEAN}
    assert step(INK) is None
    for f in (I, PI):
        for t in (I, PI, OMEGA):
            w = half(f, t)
            # Specialize the two surrounding names to the same half.
            assert w in verified_children(L(A(w, V(0))))
            assert A(w, w) in verified_children(A(L(A(w, V(0))), w))
            # The diagonal half cannot act like W on six constant supplies
            # in the actual proof. Here check W on the test input.
            assert follow(A(w, L(L(L(L(L(L(CLEAN))))))), CLEAN, head) == 7
    print("PASS clean/expanded marker, 6 common substitutions and arity-six tests")


def right_first(t):
    if isinstance(t, A):
        # A failed attempt to protect the printed application.
        right = right_first(t.x)
        if right is not None:
            return A(t.f, right)
        if isinstance(t.f, L) and isinstance(t.x, L) and isinstance(t.x.b, L):
            return apply(t.f.b, t.x)
        left = right_first(t.f)
        if left is not None:
            return A(left, t.x)
    if isinstance(t, L):
        inside = right_first(t.b)
        if inside is not None:
            return L(inside)
    return None


def hold_i(t):
    if isinstance(t, A) and t.f == I:
        u = step(t.x)
        if u is not None:
            return A(I, u)
    return step(t)


def index_first(emit, numeral):
    def scheduled(t):
        if isinstance(t, A) and t.f == emit and t.x != tick(tr(numeral)):
            return A(emit, step(t.x))
        if isinstance(t, A) and t.f == I:
            return A(I, step(t.x))
        return step(t)
    return scheduled


def main():
    marker_check()
    indices = [PI]
    for _ in range(5):
        indices.append(A(FORWARD, indices[-1]))
    nums = [PI]
    for _ in range(4):
        nums.append(L(L(A(V(0), nums[-1]))))
    more = [follow(ix, tick(tr(num)), step) for ix, num in zip(indices[1:], nums)]
    print("PASS index positions 1 through 5, double-binder path lengths", more)
    for name, output in (("normal", I), ("redex", A(I, PI)), ("expanded", INK)):
        emit = make_print(output)
        assert follow(A(emit, PI), CLEAN, head) == 3
        assert all(follow(A(emit, A(D, i)), CLEAN, head) == 4 for i in indices)
        if name == "redex":
            # Three schedules finish at PI without stopping at I PI.
            def avoid_target(t, fn):
                assert t != output
                return fn(t)
            old = [follow(A(emit, indices[1]), PI, lambda t: avoid_target(t, fn))
                   for fn in (step, hold_i, right_first)]
            assert old == [43, 43, 46]
            print("PASS withdrawn schedules overshoot the restored redex", old)
        sizes = [follow(A(emit, i), output, index_first(emit, n))
                 for i, n in zip(indices[1:], nums)]
        print(f"PASS {name}, 7 marker paths, 5 left deliveries", sizes)


if __name__ == "__main__":
    main()
