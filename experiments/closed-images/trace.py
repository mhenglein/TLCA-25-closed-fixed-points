"""Single-cut controls for weak-head traversal and packet integrity."""

from functools import cache
import json
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs" / "trace.py"))
var, lam, app, at, step, pair, I, K = (
    beta[key] for key in "var lam app at step pair I L".split()
)
z = var("mask")


def paths(q, path=""):
    yield path
    if q.op == "app":
        yield from paths(q.x, path+"l")
        yield from paths(q.y, path+"r")
    if q.op == "lam":
        yield from paths(q.y, path+"d")


def shape(q):
    assert q.normal
    n = 0
    while q.op == "lam":
        q = q.y
        n += 1
    children = []
    while q.op == "app":
        children.append(q.y)
        q = q.x
    assert q.op == "var"
    return n, children[::-1]


def degree(q):
    _, args = shape(q)
    return max([len(args)]+[degree(m) for m in args])


def probes(q, m):
    # Expose a variable head with m data slots and one extra selector.
    names = [f"arg{j}" for j in range(m)]
    bind = " ".join(names)
    b = lam(bind+" sel", app(var("sel"), *map(var, names)))
    n, args = shape(q)
    start = [b]*n+[I]*(m-len(args))
    yield start+[lam(bind, I)]
    for i, child in enumerate(args):
        for rest in probes(child, m):
            yield start+[lam(bind, var(names[i]))]+rest


def suite(q):
    p = var("payload")
    rest = p
    tests = list(probes(q, degree(q)))
    for args in reversed(tests):
        rest = app(p, *args, rest)
    u = lam("payload", rest)
    assert u.normal and not u.free
    return u, len(tests)


@cache
def outcome(q):
    # Weak-head only. Divergence or a step cap is never used as evidence.
    for _ in range(2048):
        r = q
        while r.op == "app":
            r = r.x
        if r.op == "var":
            assert r is z
            return None
        if q.op == "lam":
            return q
        q = step(q)
    raise AssertionError("unknown at step cap")


def damage(q):
    for path in paths(q):
        yield at(q, path, lambda _: z)


def audit(q):
    u, count = suite(q)
    assert outcome(app(u, q)) is q
    hits = sum(outcome(app(u, d)) is None for d in damage(q))
    assert hits == len(list(paths(q)))
    doubles = 0
    for a in paths(q):
        for b in paths(q):
            if a < b and not b.startswith(a):
                both = at(at(q, a, lambda _: z), b, lambda _: z)
                assert outcome(app(u, both)) is None
                doubles += 1
    return [count, hits, doubles]


def controls():
    n, x, y = map(var, ("n", "x", "y"))
    # This stub has a passive second field. A cut there must be
    # detected before reaching the packet binder.
    d = lam("e j discard", pair(K, var("j")))
    p = lam("n", app(n, I, d, I, n))
    u, _ = suite(p)
    c = lam("n", app(n, I, u, p, n))
    assert c.normal and not c.free
    programs = [I, K, lam("x", app(x, app(x, I))),
                lam("x y", app(x, x, app(y, lam("x", x)), y)), p]
    checked = [audit(q) for q in programs]
    blocked = intact = unsafe = stops = 0
    for k in range(4):
        num = lam("h", app(var("h"), *([I]*(k+1))))
        packet = pair(K, num)
        raw = app(num, I, c, num, pair(num, I))
        for i in range(k+4):
            stops += 1
            assert outcome(raw) is packet
            for q in damage(raw):
                r = outcome(q)
                if r is None:
                    blocked += 1
                else:
                    assert r is packet
                    intact += 1
            if i < k+3:
                raw = step(raw)
        assert raw is app(c, num, pair(num, I))
        # Negative control. Without U a mask can reach the second field.
        plain = app(num, I, p, num, pair(num, I))
        bad = [r for q in damage(plain) if (r := outcome(q)) not in (None, packet)]
        assert any(r is pair(K, z) for r in bad)
        unsafe += len(bad)
    return {"tests_and_blocked_payload_cuts": checked, "prefix_stops": stops,
            "blocked": blocked, "unchanged_packets": intact,
            "wrong_packets": 0, "wrong_without_checks": unsafe}


LEAN = r"""import FrontierResearch.ZeroReturn.Search
namespace ClosedImages

open FrontierResearch FrontierResearch.ZeroReturn.Search

-- Can agreement on a surviving field be forced for all closed terms
-- from a finite set of search tests covering just the zeros?
theorem select {ι : Type} (slots : List ι) (test : ι → Closed → Prop)
    (exception : Closed → Prop)
    (skip : Avoid exception)
    (dec : ∀ i ∈ slots, Histories.Search (test i))
    (inv : ∀ i ∈ slots, ∀ x y, Beta x y → test i x → test i y)
    (covers : ∀ x, OpenLabels.Wait.Zero x → exception x ∨ ∃ i ∈ slots, test i x) :
    ∃ i ∈ slots, ∀ x, test i x := by
  classical
  apply Classical.byContradiction
  intro no
  have misses : ∀ i ∈ slots, Avoid (test i) := by
    intro i hi
    have bad : ¬ ∀ x, test i x := fun all => no ⟨i,hi,all⟩
    obtain ⟨u,hu⟩ := Classical.not_forall.mp bad
    exact avoidable (dec i hi) u (fun x e h => hu (inv i hi x u e h))
  obtain ⟨x,hz,hx⟩ := zeroMiss (union skip (finite slots misses))
  exact hx (covers x hz)

#print axioms select
end ClosedImages
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(controls(), indent=2))
