"""Streaming verification for the two-pass supplier tower. Python 3.12."""
from dataclasses import dataclass, field
import json
from trace import Machine, app, lam, I, OMEGA, expose, replace

# Use distinct binder names for the incoming-edge checks.
N = lam("f k", app("f", "k"))
D = lam("d b t", app("d", "b", app("d", "b", "t")))
B = lam("l v", app("v", "l"))
H0 = lam("g p z", app("g", app(D, "p"), "z"))
HE = lam("g p z", app("e", app("g", app(D, "p"), "z")))
R = lam("s", app(lam("e", app("n", HE, B, N, lam("erase", lam("user", "user")),
                              app("c", "c", "s"))), I))
C = lam("c n", app("n", H0, B, N, R))
PROGRAM = app(C, C, N)

# Separate rules for result and insertion suppliers. Check each actual edge.
ALLOWED = {
    "c": ("", "c"), "n": ("c", ""), "e": ("", ""),
    "d": ("", ""), "b": ("d", "n s l d p"), "f": ("", "n s l d p"),
    "t": ("b", ""), "k": ("f", ""), "g": ("", "b f"),
    "p": ("t k g", "t k g"), "l": ("", "t k g"),
    "v": ("l", ""), "z": ("p", ""), "s": ("", "z v"),
    "erase": ("", "z v"), "zero": ("", "e"),
    "user": ("z v zero erase", "zero"),
}
ALLOWED = {k: [set(names.split()) for names in row] for k, row in ALLOWED.items()}
LIMIT = dict(c=0, n=0, e=0, d=0, b=1, f=1, t=2, k=2, g=2, p=3, l=3,
             v=4, z=4, s=5, erase=5, zero=0, user=6)


@dataclass(slots=True)
class Frame:
    arg: tuple
    rank: int = 0
    direct: set = field(default_factory=set)
    uses: set = field(default_factory=set)
    delivered: int = 0

    def receive(self, name, rank, lookup):
        self.rank = max(self.rank, rank + 1)
        (self.uses if lookup else self.direct).add(name)
        if name == "zero":
            assert lookup == (self.delivered % 2 == 1)
            self.delivered += 1


def stream(count):
    """Track the pending frames incrementally, without storing a multi-million event list."""
    stack = []
    term, env = PROGRAM, {}
    peak = high = pop_count = leaves = 0
    shared = bottom = active = None
    trace = []
    round_start = 0
    for visit in range(8_000_000):
        j = len(trace)
        peak = max(peak, len(stack))
        assert peak <= 6
        if isinstance(term, str):
            name = term
            site, rank, (term, env) = env[name]
            if stack:
                stack[-1].receive(name, rank, True)
            if name == "e":
                assert shared == site and len(stack) == 2 and active is None
                if bottom is None:
                    bottom = stack[0]
                assert stack[0] is bottom
                active = stack[1]
            if name == "zero":
                assert len(stack) == 1 and stack[0] is bottom and site == active
                active = None
                leaves += 1
        elif term[0] == "A":
            stack.append(Frame((term[2], env)))
            term = term[1]
        else:
            _, name, term = term
            frame = stack.pop()
            rank = frame.rank
            assert frame.direct <= ALLOWED[name][0] and frame.uses <= ALLOWED[name][1]
            assert rank <= 5*j + 1 + LIMIT[name]
            if stack:
                stack[-1].receive(name, rank, False)
            high = max(high, rank)
            pop_count += 1
            env = {**env, name: (visit, rank, frame.arg)}
            if name == "e":
                assert shared is None and not stack and rank == 0
                shared = visit
            if name == "zero":
                assert frame is active and len(stack) == 1 and stack[0] is bottom and rank == 1
                active = visit
            if name == "user":
                assert not stack and frame is bottom and active is None and shared is not None
                assert frame.delivered == 2*leaves
                assert leaves == (1 if j == 0 else 2**trace[-1]["relays"])
                trace.append(dict(round=j, relays=leaves, height=peak, rank=high,
                                  pops=pop_count, visits=visit+1-round_start))
                if len(trace) == count:
                    return trace
                round_start = visit + 1
                shared = bottom = None
                peak = high = pop_count = leaves = 0
    raise AssertionError("visit limit, not evidence of termination or divergence")


def literal(trace):
    """Compare with the separate full-trace evaluator and re-run opened operands."""
    machine = Machine(PROGRAM, stop=len(trace))
    start = 0
    for row, x, recv in zip(trace, machine.sites("e"), machine.sites("user"), strict=True):
        assert recv - start + 1 == row["visits"]
        assert row["height"] == max(e[1] for e in machine.events[start:recv+1])
        assert row["rank"] == max(b.rank for i, b in machine.bindings.items() if start <= i <= recv)
        uses = machine.bindings[x].uses
        assert len(uses) == row["relays"]
        operands = []
        frame = machine.bindings[recv].frame
        for use in uses:
            rd = machine.events[use][3].pop
            site = machine.bindings[rd]
            assert site.name == "zero" and site.rank == 1 and len(site.uses) == 1
            assert rd in frame.result and rd in frame.insert
            operands.append(machine.opened(rd, x, None))
        for pos, operand in enumerate(operands):
            goal = ("X", [operands[pos+1]]) if pos+1 < len(operands) else (lam("user", "user"), [])
            assert expose(operand) == goal
            assert expose(replace(operand, "X", I)) == (lam("user", "user"), [])
        start = recv + 1



# Swapping the identity call for a pair reader makes its actual operand
# distinguishable, even when the surrounding computation is left unchanged.
ENCODED = lam("call", app("call", lam("a finish",
              app(lam("ignore", "finish"), app(OMEGA, "a")))))
PACK = lam("g p z", app("e", lam("choose", app("choose", "p", app("g", app(D, "p"), "z")))))
PACK_R = lam("s", app(lam("e", app("n", PACK, B, N, lam("erase", lam("user", "user")),
                                  app("c", "c", "s"))), ENCODED))
PACK_C = lam("c n", app("n", H0, B, N, PACK_R))
PACK_PROGRAM = app(PACK_C, PACK_C, N)


def stored(trace):
    machine = Machine(PACK_PROGRAM, stop=len(trace))
    checked = []
    proj = lam("left right", "left")
    for row, x, recv in zip(trace, machine.sites("e"), machine.sites("user"), strict=True):
        uses = machine.bindings[x].uses
        assert len(uses) == row["relays"]
        frame = machine.bindings[recv].frame
        numeral = N
        for use in uses:
            rd = machine.events[use][3].pop
            site = machine.bindings[rd]
            assert site.name == "call" and site.rank == 1 and len(site.uses) == 1
            assert rd in frame.result and rd not in frame.insert
            value = machine.opened(rd, None, None)
            assert value[0:2] == ("L", "choose")
            # The exact constructor makes the first projection recover the
            # literal state. Do not try to print its enormous normal form.
            assert value[2][1] == app("choose", numeral)
            left = replace(value[2], "choose", proj)
            assert left[1] == app(proj, numeral)
            numeral = app(D, numeral)
        erasures = [i for i in frame.result if machine.bindings[i].name == "ignore"]
        assert len(erasures) == len(uses)
        numeral = N
        for i in erasures:
            assert machine.opened(i, None, None) == app(OMEGA, numeral)
            assert machine.bindings[i].uses == [] and machine.bindings[i].rank == 0
            numeral = app(D, numeral)
        checked.append(len(uses))
    return checked


if __name__ == "__main__":
    assert __debug__
    data = stream(5)
    literal(data[:4])
    print(json.dumps(dict(rounds=data, explicit_openings=4, stored=stored(data[:4])), sort_keys=True, indent=2))
