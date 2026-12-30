"""Private perturbation check for the one-binder mass recurrence."""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3].parent
sys.path.insert(0, str(ROOT / "experiments" / "resolution"))
import padded_minimum as pm  # type: ignore
from padded_minimum import B, D, M, P, advance, bare, candidate, charge, field, path, positions


def occurrences(term, target):
    return [address for address, subtree in positions(term) if subtree == target]


def letters(word):
    return sum(1 if isinstance(item, int) else letters(item[1]) for item in word)


def modify(node, address, amount):
    word, subtree = node
    if not address:
        return ((("A", word),), subtree) if amount else node
    children = list(subtree)
    child_index = int(address[0])
    children[child_index] = modify(children[child_index], address[1:], amount)
    return word, tuple(children)


def modify_letter(node, address, amount):
    word, subtree = node
    if not address:
        return (word + (10_000_000 + amount,), subtree)
    children = list(subtree)
    child_index = int(address[0])
    children[child_index] = modify_letter(children[child_index], address[1:], amount)
    return word, tuple(children)


def metrics(word):
    return {"letters": letters(word), "brackets": charge(word)}


def replay(initial_term, levels=4):
    term = initial_term
    address = occurrences(bare(term), candidate(0))[0]
    local_steps = list(path(candidate(0), B, D, P))
    rows = []
    for level in range(levels):
        found = {}
        for step, local_marks in enumerate(local_steps, start=1):
            marks = {address + suffix for suffix in local_marks}
            before = bare(term)
            p_roots = [p for p in marks if next(
                subtree for position, subtree in positions(before) if position == p
            ) == P]
            bm_roots = [p for p in marks if next(
                subtree for position, subtree in positions(before) if position == p
            ) == (B, M)]
            if step == 6:
                assert len(marks) == 1
                redex = next(
                    subtree for position, subtree in positions(before)
                    if position in marks
                )
                assert redex[1] == B
            term, paid = advance(term, marks)
            if p_roots:
                found["P"] = metrics(paid[p_roots[0]])
            if bm_roots:
                found["BM"] = metrics(paid[bm_roots[0]])
        candidates = occurrences(bare(term), candidate(0))
        assert len(candidates) == 1
        address = candidates[0]
        rows.append(found)
    return rows


def main():
    base = pm.decorate(field(0, candidate(0)))
    # The static closed field has five B occurrences. Perturb each one in
    # isolation and also perturb all five together. The syntax is unchanged.
    source = bare(base)
    sites = occurrences(source, B)
    cases = {"none": []}
    for index, site in enumerate(sites):
        cases[f"B{index}:{site}"] = [site]
    cases["all"] = sites
    cases["letter-B0"] = [sites[0]]
    result = {}
    for name, selected in cases.items():
        term = base
        for site in selected:
            if name == "letter-B0":
                term = modify_letter(term, site, 1)
            else:
                term = modify(term, site, 1)
        result[name] = {"sites": selected, "rows": replay(term)}
    print(json.dumps(result, indent=2))
    Path(
        str(Path(__file__).with_name('varied_labels.json'))
    ).write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
