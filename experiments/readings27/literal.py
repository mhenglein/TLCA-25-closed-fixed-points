"""Show both arms of T Y_n = Y_n with literal beta reductions under binders."""
import sys
from pathlib import Path
from hashlib import sha256

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "route-c"))
import beta

advance = beta.parse("λu f.f (u (λv.f v))")


def half(n):
    delta = "(λz.f(z z))"
    if n == 0:
        return delta
    ds = ["d" + str(i) for i in range(n)]
    names = ["a"] + ["b" + str(i) for i in range(n)] + ["c"] + ds
    inner = delta
    for name in reversed(ds):
        inner = f"({name} {inner})"
    block = "(λ" + " ".join(names) + "." + inner + ")"
    return "(λx.x " + block + " (λi.i)" * n + " x)"


def trace(m, target, inside_out):
    positions = []
    for _ in range(128):
        if m == target:
            return positions
        moves = list(beta.steps(m))
        if not moves:
            break
        if inside_out and len(positions) >= 2:
            pos, m = max(moves, key=lambda a: len(a[0]))
        else:
            pos, m = moves[0]
        positions.append("".join(map(str, pos)) or "root")
    raise ValueError(f"No certificate in the allotted steps {positions}")


def main():
    for n in range(9):
        d = " ".join([half(n)]*2)
        reader = beta.parse("λf." + d)
        target = beta.parse("λf.f (" + d + ")")
        # Contract the argument wrappers before the recursive head in the second arm.
        a = trace(reader, target, False)
        b = trace((advance, reader), target, True)
        digest = sha256(repr(target).encode("ascii")).hexdigest()
        print(n, "join", digest, "Y", *a, "TY", *b)
    print("PASS 9 explicit joins. No computation of P, Q or their lists.")


if __name__ == "__main__":
    main()
