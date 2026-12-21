"""Finite controls for the unmodified C021 list. No beta oracle."""
from algebra import call, head
from beta import app, lam, parse, steps
from priority import finite_errors
from wheels import I, K

delta = parse("λx.x x")
omega = (delta, delta)


def stages():
    # The literal C021 heads, with parameters, y and the old tag open.
    u = "(λx h.h (x x h))"
    a = "(λf g x w v.f x (a (e x)) ((f (s x) w (g (s x))) v))"
    b = "(λf g x.f (s x) (a (e (d x))) (g (s x)) (g x))"

    def front(arg):
        return f"({u} {u} (λr.{a} r {arg}))"

    g = f"({u} {u} (λl.{b} {front('l')} l))"
    f = front(g)

    def stage(i, x, tail=None):
        j = index[i]
        t = tail or f"({g} {j})"
        return f"({f} {j} (a {x}) {t})"

    def shell(i, z, back):
        first, second = ("y", z) if back else (z, "y")
        out = stage(i, first, f"({stage(i+1, second)} ({g} {index[i]}))")
        for j in reversed(range(i)):
            out = stage(j, f"(e {index[j]})", f"({out} ({g} {index[j]}))")
        return parse("λe s d z y t a." + out)

    index = ["z"]
    for _ in range(5):
        index.append("(s " + index[-1] + ")")
    term = parse("λe s d z y t a." + stage(0, "y"))
    path = (0,) * 7
    for i, j in enumerate(index[:-1]):
        tail = head(term, 6, path+(1,))
        term = head(term, 8, path)
        assert term == shell(i, f"(e {j})", False)
        assert tail == shell(i, f"(e (d {j}))", True)
        assert term != tail
        assert term != shell(i, "t", False)
        assert tail != shell(i, "t", True)
        path += (1, 0)
    print("10 exact shell expansions, both slots and wrong-print controls")


def markers():
    # Under a binder, pending q,x on an inert wait. Test open x before
    # closing. Test that reducing q only changes its own spelling.
    tags = (I, K, delta, omega, (I, K))
    absent = set()
    for q in tags:
        marker = (call(omega, q, 0),)
        assert head(marker, 1, (0,)) == marker
        for _, u in steps(marker):
            assert u[0][1] == 0 and u[0][0][0] == omega
            assert u[0][0][1] == q or u[0][0][1] == K
        absent.add(head((call((K, I), q, 0),), 2, (0,)))
    # K I takes only one argument. Using it as the two-argument
    # eraser leaks the open variable even though it drops the tag.
    assert absent == {((I, 0),)}
    erase = parse("λq x v.v")
    for q in tags:
        assert head((call(erase, q, 0),), 2, (0,)) == (I,)
    print("5 inert markers, two-input erasure and faulty one-input control")


def opens():
    # At the head of the actual tag Z(v) reductions either keep v last,
    # keep Z(v) last, or give the field. Use a finite field fixture.
    c = parse("λx a.a x")
    r = parse("λr t.(λx a.a x) (r r t)")
    for q in (I, K, omega, (I, K)):
        v = call(omega, q, 0)
        z = call(r, r, v)
        t = (z,)
        for i in range(3):
            assert app(t[0]) and t[0][1] == (v if i < 2 else z)
            t = head(t, 1, (0,))
        assert lam(t[0]) and t == head(((c, z),), 1, (0,))
    print("4 tag opening paths through both pending positions")


if __name__ == "__main__":
    stages()
    markers()
    opens()
    finite_errors()
