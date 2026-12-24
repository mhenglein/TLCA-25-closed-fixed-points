"""Controls for choice arities, with independent named and index contractions."""
from itertools import product
from algebra import contract, head, lam, parse, paths

identity = "(λv.v)"
step = "(λr g t.r (g t))"
# Test substitutes for the two-binder operator, and a divergent loose field.
c = "(λx a.a x)"
omega = "((λu.u u) (λu.u u))"


def numeral(n):
    s = "z"
    for _ in range(n):
        s = f"(s {s})"
    return f"(λs z.{s})"


def compile_call(k, address, inline=True):
    names = ["t" + str(j) for j in range(k)]
    loose = [omega if j == 0 else "d" for j in range(k)]
    u = "(λd.d " + " ".join(loose) + ")"
    v = "(λ" + " ".join(names + ["d"]) + ".d " + " ".join(names[::-1]) + ")"
    guard = f"h {identity} {identity}"
    if inline:
        a = f"(λd a.a (h {identity} {identity} {u} d d))"
        z = "(λg d a.a (g d d))"
    else:
        a = f"(λd.{guard} {c} (h {identity} {identity} {u} d d))"
        z = f"(λg d.{guard} {c} (g d d))"
    b = f"(h {identity} {identity} {numeral(k)} {step} {z} (h {identity} {identity} {v}))"
    # Suppress redexes in the two loose data programs under a free address
    # in the actual construction. Here they include a literal Omega.
    return contract((parse(f"λh.{guard} {a} {b}"), parse(numeral(address))), ())


def arities():
    count = 0
    for k, address in product(range(5), range(3)):
        source = compile_call(k, address)
        saved = source[1]
        for _ in range(3):
            while not lam(source):
                assert source[1] == saved
                source = head(source, 1)
                count += 1
            assert source[0][0] == 0
            source = source[0][1]
            assert source[1] == saved
            if k:
                assert any(paths(source, parse(omega)))
        # Falsification of the non-inlined version. The very first
        # opening has a stop with the wrong pending operand.
        bad = compile_call(k, address, inline=False)
        saved = bad[1]
        while not lam(bad[0]):
            bad = head(bad, 1)
        bad = head(bad, 1)
        assert not lam(bad) and bad[1] != saved
    print(count, "pending head steps across 45 openings, two reducers")


def rivals():
    # Number of initial binders in a naked open half before a head f.
    # After specialization f itself adds two, f U adds one. The bare
    # case has the correct depth too, but sends x alone to the payload.
    cases = rejected = 0
    for r in range(1, 9):
        possibilities = []
        for m, pending in product(range(12), range(4)):
            if m > r or pending + r - m != 1:
                continue
            if m + max(2-pending, 0) != r+1:
                continue
            cases += 1
            if pending == 0:
                rejected += 1
                continue
            possibilities.append((m, pending))
        assert possibilities == [(r, 1)]
    assert rejected == 8
    print(cases, "depth candidates,", rejected, "bare-head traps")


def diagonal():
    # Emissions are interleaved. Some never arrive. A later event may
    # invalidate earlier decisions to spare names with a smaller rank.
    from random import Random
    rng = Random(151)
    for trial in range(50):
        jobs = [(e, n) for n in range(3, 19) for e in range(n+1)]
        events = [(job, rng.randrange(100)) for job in jobs
                  for _ in range(rng.randrange(30))]
        rng.shuffle(events)
        alive = set(range(120))
        submissions = {job: set() for job in jobs}
        for job, name in events:
            submissions[job].add(name)
            n = job[1]
            if name in alive and sum(i < name for i in alive) >= n-3:
                alive.remove(name)
        for (e, n), names in submissions.items():
            assert len(names & alive) + 2 < n
        # Check stabilization on extending an already processed schedule
        # by arbitrarily many events with quotas protecting a given rank.
        spare = sorted(alive)[:8]
        for _ in range(200):
            n = rng.randrange(11, 24)
            alive.difference_update(sorted(alive)[n-3:n-2])
        assert sorted(alive)[:8] == spare
    print(50*len(jobs), "interleaved menus and 50 stabilization tests")


if __name__ == "__main__":
    arities()
    rivals()
    diagonal()
