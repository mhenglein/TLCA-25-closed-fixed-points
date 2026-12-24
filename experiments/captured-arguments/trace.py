"""Test identity calls with one pair of open dynamic bindings. Python 3.12."""
from dataclasses import dataclass, field
from functools import cache
import json

# Raw finite terms. Rigid names are disjoint from all binder names here.
def lam(names, body):
    for name in reversed(names.split()):
        body = ("L", name, body)
    return body


def app(head, *args):
    for arg in args:
        head = ("A", head, arg)
    return head


def power(w, b, t):
    for _ in range(b):
        t = app(w, t)
    return t


I = lam("zero", "zero")
K = lam("drop give", "give")
om = lam("om", app("om", "om"))
OMEGA = app(om, om)
RIGID = {"X", "Z", "end", "seed", "result"}


def driver(f, b, label):
    """The actual two-argument gates, not a precomputed iteration count."""
    def gate(t):
        return app("h", label, app(app("w", I), app("w", t)))

    def decorate(t):
        if isinstance(t, str):
            return gate(t)
        tag, a, u = t
        return gate((tag, a if tag == "L" else decorate(a), decorate(u)))

    update = lam("t", app("h", label, power("w", b, "t")))
    d = lam("d h w", gate(app(decorate(f), app("d", "d", "h", update))))
    return app(d, d, K, I)


def stream(b, extra=False):
    """Constant F. Its stream stores growing delays. No recursive input is used."""
    def alias(u):
        return app(lam("alias", "alias"), u) if extra else u

    update = lam("t", app("h", OMEGA, power(alias("w"), b, alias("t"))))
    step = lam("d h w select", app("select", app("w", lam("finish", "finish")),
                                  app("d", "d", "h", update)))
    return lam("unused", app(step, step, K, I))


def pick(f, j):
    return app(app(f, OMEGA), *([lam("first rest", "rest")] * j),
               lam("first rest", "first"), "end")


@dataclass
class Frame:
    push: int
    operand: tuple
    pop: int | None = None
    result: list = field(default_factory=list)
    insert: list = field(default_factory=list)


@dataclass
class Binding:
    name: str
    frame: Frame
    rank: int
    uses: list = field(default_factory=list)


class Machine:
    """Keep the allocation index, not just a name or an inlined value."""
    def __init__(self, term, stop=None):
        self.events, self.bindings = [], {}
        stack, env = [], {}
        for i in range(500_000):
            height = len(stack)
            if isinstance(term, str):
                if term not in env:
                    self.events.append(("display", height, term, None))
                    if stop is None and term == "end" and not stack:
                        return
                    raise AssertionError(("unexpected display", term, height))
                owner = env[term]
                top = stack[-1] if stack else None
                self.events.append(("use", height, owner, top))
                if top:
                    top.insert.append(owner)
                self.bindings[owner].uses.append(i)
                term, env = self.bindings[owner].frame.operand
            elif term[0] == "A":
                _, op, arg = term
                stack.append(Frame(i, (arg, env)))
                self.events.append(("push", height, None, stack[-1]))
                term = op
            else:
                assert stack
                _, name, term = term
                frame = stack.pop()
                frame.pop = i
                rank = max((self.bindings[p].rank + 1 for p in frame.result + frame.insert),
                           default=0)
                self.bindings[i] = Binding(name, frame, rank)
                self.events.append(("pop", height, name, frame))
                env = {**env, name: i}
                if stack:
                    stack[-1].result.append(i)
                if name == "user" and stop is not None:
                    stop -= 1
                    if not stop:
                        return
        raise AssertionError("visit limit, not evidence of divergence")

    def sites(self, name):
        return [i for i, ev in self.bindings.items() if ev.name == name]

    def reading(self, omitted=()):
        # A comparison on all retained lookup events, including dynamic sharing.
        names = {i: n for n, (i, q) in enumerate(
            (p for p in self.bindings.items() if p[1].name not in omitted))}
        out = []
        for kind, height, key, frame in self.events:
            if kind == "display":
                out.append((kind, height, key))
            elif kind == "use":
                if key in names:
                    out.append((kind, height, names[key], names.get(frame.pop) if frame else None))
            elif frame.pop in names:
                out.append((kind, height, names[frame.pop], key))
        return out

    def opened(self, pop, x, z):
        """Expand only finite saved closures. In particular X and Z remain names."""
        @cache
        def expand(p):
            if p == x:
                return "X"
            if p == z:
                return "Z"
            return walk(*self.bindings[p].frame.operand)

        def walk(t, env):
            if isinstance(t, str):
                return expand(env[t]) if t in env else t
            tag, a, b = t
            if tag == "A":
                return app(walk(a, env), walk(b, env))
            return lam(a, walk(b, {k: v for k, v in env.items() if k != a}))

        return expand(pop)


# Independent check on literal terms by explicit substitution. In weak head
# steps all inserted free names in these tests are rigid, disjoint from binders.
def replace(t, name, arg):
    if isinstance(t, str):
        return arg if t == name else t
    tag, a, b = t
    if tag == "L":
        assert a not in RIGID
        return t if a == name else lam(a, replace(b, name, arg))
    return app(replace(a, name, arg), replace(b, name, arg))


def expose(t):
    args = []
    for _ in range(100_000):
        if isinstance(t, str):
            assert t in RIGID
            return t, args[::-1]
        if t[0] == "A":
            args.append(t[2])
            t = t[1]
        elif args:
            t = replace(t[2], t[1], args.pop())
        else:
            return t, []
    raise AssertionError("explicit head-step budget exhausted")


def verify(group, machine, z, x, size, recipient, literal, one_name=False):
    """Test a specified interval with the *actual* common pop or untouched stack."""
    uses = machine.bindings[z].uses
    assert len(uses) == 1
    end = uses[0]
    h = machine.events[end][1]
    assert machine.events[z][1] == h + 1
    assert min(e[1] for e in machine.events[z + 1:end + 1]) == h
    hits = [u for u in machine.bindings[x].uses if z < u < end]
    assert len(hits) == size
    relays = []
    for k, u in enumerate(hits):
        kind, height, owner, frame = machine.events[u]
        assert (kind, height, owner) == ("use", h + 1, x)
        r = frame.pop
        assert u < r and x in frame.insert
        assert machine.events[r][1] == h + 1
        assert machine.bindings[r].name == group
        lookup, = machine.bindings[r].uses
        after = hits[k + 1] if k + 1 < size else end
        assert r < lookup < after and machine.events[lookup][1] == h
        if recipient is not None:
            target = machine.bindings[recipient].frame
            assert machine.events[lookup][3] is target
            assert r in target.result and r in target.insert
        relays.append(r)
    assert len(set(relays)) == size
    if literal:
        # Read the saved syntax anew. This uses neither event order in a
        # subtree nor the expression for the numerals we expect to find.
        terms = [machine.opened(r, x, z) for r in relays]
        for k, term in enumerate(terms):
            expected = ("X", [terms[k + 1]]) if k + 1 < size else ("Z", [])
            assert expose(term) == expected
            assert expose(replace(term, "X", I)) == ("Z", [])
        if one_name:
            terms = [machine.opened(r, x, None) for r in relays]
            for k, term in enumerate(terms):
                head, args = expose(term)
                if k + 1 < size:
                    assert (head, args) == ("X", [terms[k+1]])
                else:
                    assert not args and head[0] == "L"
                    assert expose(app(head, "result")) == ("result", [])
                assert expose(app(replace(term, "X", I), "result")) == ("result", [])
    return relays

def controls():
    result = []
    for b, limit in [(2, 7), (3, 5), (5, 4)]:
        literal_cases = pulses = leaves = 0
        for j in range(2, limit + 1):
            # Identity F gives arbitrarily deep visits and no assumed collision.
            base = lam("user", "user")
            a, u = (Machine(app(driver(base, b, tag), "end"), j + 1)
                    for tag in (I, OMEGA))
            assert a.reading() == u.reading()
            for name, offset in (("d", 0), ("h", 1), ("w", 2)):
                assert [a.bindings[v].rank for v in a.sites(name)] == [
                    k + offset for k in range(j + 1)]
            w = a.sites("w")
            # The first copy has an extra pending frame and must always
            # finish. The second has the original (possibly permanent) frame.
            s, t = a.bindings[w[j]].uses[:2]
            outer, other = (a.events[k][3].pop for k in (s, t))
            final = a.events[a.bindings[outer].uses[0]][3].pop
            assert a.bindings[final].name == "zero"
            assert a.bindings[final].uses[0] < other
            for i in range(1, j):
                size = b ** (j - i)
                literal = size <= 81
                for start, target in [(outer, final), (other, None)]:
                    selected = verify("t", a, start, w[i], size, target, literal,
                                      one_name=(start == outer))
                    assert all(a.bindings[v].rank == i + 3 for v in selected)
                    pulses += 1
                    leaves += size
                    literal_cases += int(literal)

            # This is a real reduction of a *fixed* finite term in each
            # context. Contract the b+1 aliases in the step template.
            plain, expanded = (Machine(pick(stream(b, extra), j)) for extra in (False, True))
            assert expanded.reading({"alias"}) == plain.reading()
            for run in (plain, expanded):
                w = run.sites("w")
                assert len(w) == j + 1
                z = run.events[run.bindings[w[j]].uses[0]][3].pop
                finish, = run.sites("finish")
                for i in range(j):
                    size = b ** (j - i)
                    literal = size <= 81
                    relays = verify("zero" if i == 0 else "t", run, z, w[i], size,
                                    finish, literal, one_name=True)
                    pulses += 1
                    leaves += size
                    literal_cases += int(literal)
            assert not any(q.name == "alias" for q in plain.bindings.values())
        result.append(dict(base=b, max_depth=limit, intervals=pulses, relays=leaves,
                           explicit_intervals=literal_cases,
                           final_zero_uses=len(plain.bindings[plain.sites("w")[0]].uses)))
    return result


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(controls(), sort_keys=True, indent=2))
