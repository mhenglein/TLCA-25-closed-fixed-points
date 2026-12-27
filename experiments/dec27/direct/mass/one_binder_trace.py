"""Private replay for the one-binder B B lineage in S26-2040.

This imports the repository's existing labelled parallel beta controls but
writes only a compact trace to the direct-review directory.  It does not
modify the repository or the pinned candidate.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3].parent
sys.path.insert(0, str(ROOT / "experiments" / "resolution"))

from padded_minimum import (  # type: ignore
    B,
    D,
    P,
    advance,
    bare,
    candidate,
    charge,
    field,
    path,
    positions,
)


def occurrences(term, target):
    return [address for address, subtree in positions(term) if subtree == target]


def selected_p_roots(term, marks):
    return [address for address in marks if next(
        (subtree for position, subtree in positions(term) if position == address),
        None,
    ) == P]


def replay(levels: int = 4):
    # Put one exact candidate path inside a closed field.  At the end of each
    # path the old candidate is reconstructed at a strictly deeper address.
    term = __import__("padded_minimum").decorate(field(0, candidate(0)))
    address = occurrences(bare(term), candidate(0))[0]
    rows = []

    local_steps = list(path(candidate(0), B, D, P))
    for level in range(levels):
        row = {
            "level": level,
            "candidate_address_before": address,
            "steps": [],
        }
        for step, local_marks in enumerate(local_steps, start=1):
            marks = {address + suffix for suffix in local_marks}
            before = bare(term)
            p_roots = selected_p_roots(before, marks)
            b_m_roots = [p for p in marks if next(
                (subtree for position, subtree in positions(before) if position == p),
                None,
            ) == (B, __import__("padded_minimum").M)]
            if p_roots:
                assert all(
                    next(subtree for position, subtree in positions(before) if position == p)
                    == P
                    for p in p_roots
                )
            if b_m_roots:
                assert all(
                    next(subtree for position, subtree in positions(before) if position == p)
                    == (B, __import__("padded_minimum").M)
                    for p in b_m_roots
                )
            supply_arg_is_B = None
            if step == 6:
                if len(marks) != 1:
                    raise AssertionError((level, step, marks))
                supply_redex = next(iter(marks))
                supplied = next(
                    subtree for position, subtree in positions(before)
                    if position == supply_redex
                )
                supply_arg_is_B = supplied[1] == B
            term, paid = advance(term, marks)
            row["steps"].append({
                "step": step,
                "mark_count": len(marks),
                "selected_P_roots": p_roots,
                "selected_P_root_charges": [charge(paid[p]) for p in p_roots],
                "selected_BM_roots": b_m_roots,
                "selected_BM_root_charges": [charge(paid[p]) for p in b_m_roots],
                "step6_supply_arg_is_B": supply_arg_is_B,
                "paid_max": max(charge(word) for word in paid.values()),
            })

        candidates = occurrences(bare(term), candidate(0))
        if len(candidates) != 1:
            raise AssertionError((level, candidates))
        row["candidate_address_after"] = candidates[0]
        row["P_occurrences_after"] = occurrences(bare(term), P)
        rows.append(row)
        address = candidates[0]

    return rows


if __name__ == "__main__":
    rows = replay()
    out = Path(str(Path(__file__).with_name('one_binder_trace.json')))
    out.write_text(json.dumps(rows, indent=2) + "\n")
    print(json.dumps(rows, indent=2))
    print("trace_sha256", hashlib.sha256(out.read_bytes()).hexdigest())
