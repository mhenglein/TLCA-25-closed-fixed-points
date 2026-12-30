"""Private labelled trace for the one-binder old-P lineage.

This imports the pinned read-only controls.  It writes trace.json next to this
file, never into the repository.  Labels are inspected only at the selected P
and B M roots; the bare term is checked by the existing advance assertions.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4].parent
OUT = Path(str(Path(__file__).with_name('trace.json')))
sys.path.insert(0, str(ROOT / "experiments" / "resolution"))
import padded_minimum as pm  # type: ignore


def occurrences(term, target):
    return [p for p, u in pm.positions(pm.bare(term)) if u == target]


def modify(node, address, tag="A"):
    word, subtree = node
    if not address:
        return (((tag, word),), subtree)
    children = list(subtree)
    i = int(address[0])
    children[i] = modify(children[i], address[1:], tag)
    return word, tuple(children)


def at_label(term, address):
    for bit in address:
        term = term[1][int(bit)]
    return term


def marker_charges(word):
    return [pm.charge(x[1]) for x in word if isinstance(x, tuple)]


def marker_tokens(word):
    return [[x[0], pm.charge(x[1])] for x in word if isinstance(x, tuple)]


def replay(term, levels=3):
    address = occurrences(term, pm.candidate(0))[0]
    steps = list(pm.path(pm.candidate(0), pm.B, pm.D, pm.P))
    rows = []
    for level in range(levels):
        row = {"level": level}
        for local_marks in steps:
            marks = {address + suffix for suffix in local_marks}
            bare = pm.bare(term)
            for position in marks:
                subtree = pm.at(bare, position)
                if subtree not in (pm.P, (pm.B, pm.M)):
                    continue
                node = at_label(term, position)
                halves = [child for child in node[1]
                          if isinstance(child[1], tuple) and len(child[1]) == 1]
                key = "P" if subtree == pm.P else "BM"
                row[key] = {
                    "address": position,
                    "half_marker_tokens": [marker_tokens(h[0]) for h in halves],
                    "half_marker_charges": [marker_charges(h[0]) for h in halves],
                    "half_brackets": [pm.charge(h[0]) for h in halves],
                }
            term, _ = pm.advance(term, marks)
        address = occurrences(term, pm.candidate(0))[0]
        rows.append(row)
    return rows


base = pm.decorate(pm.field(0, pm.candidate(0)))
sites = occurrences(base, pm.B)
cases = {
    "unperturbed": base,
    "live_B0_A_wrapper": modify(base, sites[0]),
    "live_B0_R_wrapper": modify(base, sites[0], "R"),
    "unrelated_terminal_A_wrapper": modify(base, sites[-1]),
}
result = {"B_sites": sites, "cases": {name: replay(term) for name, term in cases.items()}}
OUT.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
