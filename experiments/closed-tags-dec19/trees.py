"""Closed-tag obstruction. Run with Python 3 and -B. See notes/closed-tags-dec19.md."""
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "small-census"))
import tagneed as T


def missing_tree(kids, apps, flow, leaves):
    """Return a pattern with no possible root label, or None (unknown)."""
    states = [(set(leaves), "x")]
    for left, u in states:
        if not left:
            return u
        for right, v in states[:]:
            for a, b, s, t in ((left, right, u, v), (right, left, v, u)):
                roots = {i for i in apps
                         if flow[kids[i][0]] & a and flow[kids[i][1]] & b}
                if not any(old <= roots for old, _ in states):
                    states.append((roots, f"({s} {t})"))
    return None


def certificate(m, hits):
    """Only a missing family of tags. Need must be checked separately."""
    kind, kids, occ, flow = T.flows(m)
    apps = [i for i, t in enumerate(kind) if t == "a"]
    outer = {z for i in hits for z in flow[kids[i][1]] if z in occ}
    inner = {b for z in outer for b in flow[kids[z][0]] if b in occ}
    max_arity = 0
    holes = {}
    for b in sorted(inner):
        body = kids[b][0]
        if kind[body] == "l":
            continue
        head, arity = T.head_spine(kind, kids, body)
        if head in occ[b]:
            max_arity = max(max_arity, arity)
            continue
        tree = missing_tree(kids, apps, flow, occ[b])
        if tree is None:
            return None
        holes[b] = tree
    return max_arity, holes


def make_tag(proof, extra):
    """Represent a tree with a single variable, bound by the nearest lambda."""
    bound, holes = proof
    x = ("v", 0)
    parts = [T.S.parse("λx." + tree)[1] for tree in holes.values()]
    body = x
    for part in parts + [x] * (bound + 1 + extra):
        body = ("a", body, part)
    assert set(parts) <= set(T.subterms(body))
    head, arity = body, 0
    while head[0] == "a":
        arity += 1
        head = head[1]
    assert head == x and arity > bound
    assert all(t[0] == "a" or t == x for t in T.subterms(body))
    return ("a", T.OMEGA, ("l", ("l", body)))


def observed(m, tags):
    return {t for r in T.bfs(m, limit=400, cap=220)
            for t in T.subterms(r) if t in tags}


def controls():
    # Both size-12 examples have actual Omega heads but only relevant binders.
    for term in ("λx y.y (λz.z z) (x x)", "λx y.y y (x (λz.z z))"):
        m = T.ddp(T.S.parse(term))
        hits = T.flow_check(m)[0]
        assert hits and all(T.label(m)[2].values())
        assert certificate(m, hits) is not None
    # A closed tag occurs literally. Excluding the tail must allow this tag.
    f = T.S.parse("λx y.x ((λd.d d) (λd.d d) (λz u.u u))")
    m = T.ddp(f)
    hits = T.flow_check(m)[0]
    literal = T.S.parse("(λd.d d) (λd.d d) (λz u.u u)")
    assert literal == make_tag((0, {}), 0)
    assert observed(m, {literal}) == {literal}
    assert hits and certificate(m, hits)[0] >= 1
    # A self-loop accepts every tree. A missing child edge breaks that control.
    kids = [(), (0, 0)]
    assert missing_tree(kids, [1], [{0, 1}, {1}], [0]) is None
    assert missing_tree(kids, [1], [{0}, {1}], [0]) is not None
    # The tag test alone would accept a constant. Never drop need.
    f = T.S.parse("λx y.y")
    m = T.ddp(f)
    assert certificate(m, T.flow_check(m)[0]) is not None
    assert T.N.certificate(f) is None


def run():
    controls()
    counts = Counter()
    for n in (12, 13):
        for f in T.C.normals(n, 0):
            m = T.ddp(f)
            hits = T.flow_check(m)[0]
            if not hits:
                continue
            counts["refused"] += 1
            if T.N.certificate(f) is None:
                continue
            counts["need"] += 1
            proof = certificate(m, hits)
            if proof is None:
                continue
            family = {make_tag(proof, i) for i in range(3)}
            assert len(family) == 3 and not observed(m, family)
            counts["trees"] += 1
            counts["non-I"] += int(not all(T.label(m)[2].values()))
            print(n, T.C.show(f), proof)
    print(dict(counts))
    assert (counts["refused"], counts["need"], counts["trees"]) == (79, 54, 31)


if __name__ == "__main__":
    run()
