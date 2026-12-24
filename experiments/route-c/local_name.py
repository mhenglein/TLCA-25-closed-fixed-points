"""Local-name test. Two independent reducers. Small prints in (686)."""
import beta
from held import both
from trace_width import I, OMEGA

# Keep the stage and tail duplications. Simplify the future prints and
# index arithmetic. In the actual proof they can be arbitrary fixed code.
f = r"(\f g p v w.f f g p (a (\b.b (\t.t))) ((f f g p v (g f g p)) w))"
g = r"(\f g p.(f f g p (a (\b.b (\t.t))) (g f g p)) (g f g p))"
o = r"(\d c b n.n)"


def stage(u):
    return beta.parse(rf"\x y a.{f} {f} {g} {o} (a (\b.b ({u}))) ({g} {f} {g} {o})")


def raw(t, depth=0):
    # x, y are outside the list's a. Verify x (y a) survives intact.
    if isinstance(t, int):
        return 0
    if t == (depth+2, (depth+1, depth)):
        return 1
    return sum(raw(v, depth+beta.lam(t)) for v in t)


def open_paths():
    s = stage("x (y a)")
    z = stage("x")
    frontier = {(s, z)}
    total = 0
    for _ in range(6):
        nxt = set()
        for u, v in frontier:
            assert raw(u[0][0][0]) == 1
            lhs, rhs = both(u), dict(both(v))
            assert [p for p, _ in lhs] == list(rhs)
            for p, r in lhs:
                assert raw(r[0][0][0]) == 1
                nxt.add((r, rhs[p]))
                total += 1
        frontier = nxt
    print(total, "matched stage edges, depth 6")


def axes():
    # Keep one outer lambda for whichever variable is still free.
    literal = stage("x (y a)")[0][0]
    for r in (I, OMEGA):
        a = (r,)
        left = (beta.subst(literal, a),)
        right = (beta.subst(literal, a, 1),)
        # Rewrite the designated datum via substitution in a template
        # with one free letter. No reductions in the stage are needed.
        template = stage("y")[0][0]
        for src, field in ((left, (0, r)), (right, r)):
            target = (beta.subst(template, field),)
            assert target in dict(both(src)).values()
            assert (OMEGA, target) in dict(both((OMEGA, src))).values()
    # Applying just an ordinary binder is insufficient to erase a.
    assert beta.parse(r"\x a.x a") in dict(both(beta.parse(r"\x a.x ((\r.r) a)"))).values()
    print("both specializations for K I and K Omega, list and driver")


if __name__ == "__main__":
    axes()
    open_paths()
