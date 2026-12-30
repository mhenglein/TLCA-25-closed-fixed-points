"""H27-0017 local labelled fork check.

This imports the pinned read-only controls and inspects the exact redex at
address 000000 after the first two old-path rounds.  It does not modify the
repository or run the full v2 installation.
"""
from __future__ import annotations
from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))

import padded_minimum as pm  # type: ignore
from payments import B, D, P, candidate, path


def at(term, address):
    for bit in address:
        term = term[1][int(bit)]
    return term


def map_word(word, replacements):
    if word in replacements:
        return replacements[word]
    return tuple(
        (x[0], map_word(x[1], replacements))
        if isinstance(x, tuple) and len(x) == 2 and x[0] in ("A", "R")
        else x
        for x in word
    )


def map_tree(term, replacements):
    word, tree = term
    if isinstance(tree, tuple):
        return map_word(word, replacements), tuple(
            map_tree(child, replacements) for child in tree
        )
    return map_word(word, replacements), tree


def fmt_word(word):
    def show(x):
        if isinstance(x, tuple) and len(x) == 2 and x[0] in ("A", "R"):
            return f"{x[0]}[{show(x[1])}]"
        if isinstance(x, tuple):
            return "".join(show(y) for y in x)
        return str(x)

    return show(word)


def main():
    raw = candidate(0)
    source = pm.decorate(raw)
    steps = list(path(raw, B, D, P))
    assert len(steps) == 8
    for marks in steps[:2]:
        source, _ = pm.advance(source, marks)

    # This is the actual third old-path redex: (lambda d. d) D.
    redex = "000000"
    app_node = at(source, redex)
    binder = at(source, redex + "0")[0]
    body = at(source, redex + "00")[0]
    value = at(source, redex + "1")[0]
    app_word = app_node[0]
    assert app_word == (6,)
    assert fmt_word(binder) == "7R[8R[9]10]11"
    assert body == (12,)
    assert value == (21,)

    # Exact labelled beta square from padded_minimum.advance:
    #   app[(lambda d.d)^binder, D^value]
    #       -> app R[binder] body A[binder] value
    reduced, paid = pm.advance(source, {redex})
    assert paid[redex] == binder
    expected = (
        app_word
        + (("R", binder),)
        + body
        + (("A", binder),)
        + value
    )
    assert at(reduced, redex)[0] == expected
    assert fmt_word(expected) == "6R[7R[8R[9]10]11]12A[7R[8R[9]10]11]21"

    # Two assignments to the same original binder produce a commuting square.
    a, b = (101,), (202,)
    source_a = map_tree(source, {binder: a})
    source_b = map_tree(source, {binder: b})
    reduced_a, paid_a = pm.advance(source_a, {redex})
    reduced_b, paid_b = pm.advance(source_b, {redex})
    assert pm.bare(reduced_a) == pm.bare(reduced_b) == pm.bare(reduced)
    assert reduced_a == map_tree(reduced, {binder: a})
    assert reduced_b == map_tree(reduced, {binder: b})
    out_a = at(reduced_a, redex)[0]
    out_b = at(reduced_b, redex)[0]
    assert paid_a[redex] == a and paid_b[redex] == b
    assert fmt_word(out_a) == "6R[101]12A[101]21"
    assert fmt_word(out_b) == "6R[202]12A[202]21"

    # A mixed one-sided cut is not the result of this contraction.
    mixed = app_word + (("R", a),) + body + (("A", b),) + value
    assert mixed != out_a and mixed != out_b

    # The tails have independent origins: changing only body/value labels is
    # compatible with the same shared binder payload on R and A.
    tail_shifted = map_tree(source, {body: (301,), value: (401,)})
    shifted, _ = pm.advance(tail_shifted, {redex})
    assert fmt_word(at(shifted, redex)[0]) == "6R[7R[8R[9]10]11]301A[7R[8R[9]10]11]401"

    # Negative control: syntactically identical redexes with distinct binder
    # origins can be reduced one-sidedly.  Syntax identity is not enough.
    identity = (0,)  # lambda body of I in the de Bruijn controls
    pair = ((identity, identity), (identity, identity))
    pair_labeled = pm.decorate(pair)
    pair_out, pair_paid = pm.advance(pair_labeled, {"0"})
    assert pair_paid.keys() == {"0"}
    assert pair_out[1][1][0] == pair_labeled[1][1][0]

    print("source_app", fmt_word(app_word))
    print("binder", fmt_word(binder))
    print("body", fmt_word(body), "value", fmt_word(value))
    print("square", fmt_word(expected))
    print("a_side", fmt_word(out_a))
    print("b_side", fmt_word(out_b))
    print("mixed_rejected", fmt_word(mixed))
    print("tail_shift", fmt_word(at(shifted, redex)[0]))
    print("negative_control", "identical syntax, distinct origins -> one-sided reduction")
    print("PASS")


if __name__ == "__main__":
    main()
