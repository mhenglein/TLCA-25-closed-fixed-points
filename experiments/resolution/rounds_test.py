"""Bounded full-round control for the prescribed-call test.

Run from the repository root with Python 3.12:
    python3.12 -IB experiments/resolution/rounds_test.py

This is a covered negative control. It uses the m=2 common-label collision.
Each of five rounds has two syntactic links to an unsupplied binder.
"""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import common_labels as labels  # noqa: E402
from walk_words import binder, contract, kind, positions, redexes, run, subst  # noqa: E402


def full(term):
    """One structural full development of redexes present at the start."""
    if kind(term) == "x":
        return term
    if kind(term) == "l":
        return (full(term[0]),)
    if kind(term[0]) == "l":
        return subst(full(term[0][0]), full(term[1]))
    return full(term[0]), full(term[1])


def weak_link(term, address):
    """Weak necessary link: duplicate parameter, operand use, outer ref."""
    nodes = dict(positions(term))
    parameter = address + "0"
    body = address + "00"
    copies = []
    operand_copies = []
    for path, value in nodes.items():
        if not path.startswith(body) or not isinstance(value, int):
            continue
        if binder(nodes, path) != parameter:
            continue
        copies.append(path)
        if path.endswith("1") and kind(nodes[path[:-1]]) == "a":
            operand_copies.append(path)

    refs = []
    argument = nodes[address + "1"]
    for path, value in positions(argument, address + "1"):
        if not isinstance(value, int):
            continue
        owner = binder(nodes, path)
        # The empty address is a real binder at the root.
        if address.startswith(owner):
            refs.append((path, owner))

    if len(copies) < 2 or not operand_copies or not refs:
        return None
    return {
        "copies": tuple(copies),
        "operand_copies": tuple(operand_copies),
        "refs": tuple(refs),
        "argument_has_t": any(value == "x" for _, value in positions(argument)),
    }


def inside_out_round(term):
    """Deepest first leaves the addresses of the remaining old redexes intact."""
    steps = sorted(redexes(term), key=len, reverse=True)
    hits = []
    for address in steps:
        assert address in redexes(term)
        data = weak_link(term, address)
        if data is not None:
            hits.append((address, data))
        term = contract(term, address)
    return term, steps, hits


def collision(m=2, n=1, shifts=(0, 1)):
    """Build two inert fillings and paths to one literal target."""
    source = labels.prefix(n + max(shifts), labels.wrap(m, "x"))
    paths = []
    for i, shift in enumerate(shifts):
        path = [""] * shift
        path += ["1" * n] * (max(shifts) - shift)
        path += ["1" * n + p for p in labels.openings(m, i)]
        paths.append(path)
    fixed = labels.steps(labels.wrap(m, labels.label(m, 0)), labels.openings(m, 0))
    target = labels.prefix(n, fixed)
    for i, path in enumerate(paths):
        assert labels.steps(labels.fill(source, labels.label(m, i)), path) == target
    return source, paths, target


def main():
    if not __debug__:
        raise SystemExit('Run without -O')
    source, paths, target = collision()
    k = max(map(len, paths))
    assert [len(path) for path in paths] == [2, 4]
    assert k == 4
    endpoints = [labels.steps(source, path) for path in paths]
    assert all(any(value == "x" for _, value in positions(endpoint))
               for endpoint in endpoints)

    print("collision m=2 n=1")
    print("paths:", paths, "k:", k)
    print("open endpoint t positions:", [
        [path for path, value in positions(endpoint) if value == "x"]
        for endpoint in endpoints
    ])
    print("closed endpoints equal:", True)

    term = source
    rows = []
    for round_no in range(k + 1):
        links = []
        for address in redexes(term):
            data = weak_link(term, address)
            if data is not None:
                links.append((address, data))
        expected = full(term)
        actual, steps, hits = inside_out_round(term)
        assert actual == expected
        rows.append((round_no, sum(1 for _ in positions(term)),
                     len(redexes(term)), links, steps, hits))
        term = expected

    for round_no, nodes, count, links, steps, hits in rows:
        print(f"round {round_no}: nodes={nodes} redexes={count} weak_links={len(links)}")
        for address, data in links:
            print("  link", address, "copies", data["copies"],
                  "operand", data["operand_copies"], "refs", data["refs"],
                  "argument_has_t", data["argument_has_t"])
        print("  inside-out steps:", steps)
        print("  inside-out weak hits:", [address for address, _ in hits])

    assert all(len(links) == 2 and len(hits) == 2
               for _, _, _, links, _, hits in rows)
    for index, _, _, links, _, hits in rows:
        expected_owner = "11" if index == 0 else ""
        assert sorted(links) == sorted(hits)
        for _, data in links + hits:
            assert not data["argument_has_t"]
            assert {owner for _, owner in data["refs"]} == {expected_owner}

    events = run(source)
    trace = [(event.action, event.address, event.owner) for event in events]
    print("open walk:", trace)
    assert trace == [
        ("a", "", -1),
        ("l", "0", 0),
        ("x", "00", 0),
        ("a", "1", -1),
        ("l", "10", 3),
        ("x", "100", 3),
        ("s", "11", -1),
    ]
    assert [(event.action, event.address, event.owner)
            for event in run(full(source))] == [("s", "", -1)]
    print("round 0 supplier refs are the unsupplied binder 11")
    print("round 1 supplier refs are the residual root binder, still unsupplied")
    print("PASS. Recurring candidates refer only to an unsupplied binder.")


if __name__ == "__main__":
    main()
