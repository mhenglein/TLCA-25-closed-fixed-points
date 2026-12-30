"""Compressed checks for the uniform B2 relay tiling.

The proof uses the four-token alphabet directly; it does not construct the
2**k mixed block words or expand a k-layer lambda term.
"""
from pathlib import Path
import re


OUT = Path(__file__).resolve().parent
Z = "ARRRRRAA"
Y = "ARRARRAA"
TILES = {"RR": 2, "RRA": 3, "AA": 2, "AR": 2}


def tau(block: str) -> tuple[str, ...]:
    if block == Z:
        return ("RR", "AA", "AR", "RR")
    if block == Y:
        return ("RRA", "AA", "RRA")
    raise ValueError(block)


def encoded(blocks: tuple[str, ...]) -> str:
    return "".join(tile for block in blocks for tile in tau(block))


def check_symbolic_identity(blocks: tuple[str, ...]) -> None:
    word = "".join(blocks)
    assert encoded(blocks) == word[-4:] + word[:-4]


def main() -> None:
    assert encoded((Z,)) == Z[-4:] + Z[:-4] == "RRAAARRR"
    assert encoded((Y,)) == Y[-4:] + Y[:-4] == "RRAAARRA"

    # Representative mixed words; the report proves the identity for every
    # concatenation because all blocks end in the common suffix RRAA.
    for blocks in (
        (Z,), (Y,), (Z, Y), (Y, Z), (Z, Z, Y),
        (Y, Z, Y, Z), (Z, Y, Y, Z, Y),
    ):
        check_symbolic_identity(blocks)

    # Five relay tokens always consume at least ten A/R symbols, so an edge
    # made from any five-token chunk has graph weight |v|-8 >= 2.
    assert min(TILES.values()) == 2
    assert 5 * min(TILES.values()) - 8 == 2
    assert max(TILES.values()) == 3

    demand = (OUT / "demand.log").read_text()
    assert re.search(r"^4 blocks 16 required, 1258 seen", demand, re.MULTILINE)
    tiling = (OUT.parent / "joint" / "relaycheck.log").read_text()
    assert "period rotations and 5-token cuts 1022" in tiling
    assert "relay 3 right-origin paths 85 depth 9" in tiling

    # At four layers the mixed graph already has a positive cycle (+8), while
    # pure Z retains the certificate; the uniform construction therefore uses
    # five tokens/layers.
    controls = (OUT / "phase-controls.log").read_text()
    assert "ARRRRRAAARRARRAA edges 123454" in controls
    assert "('UNKNOWN', (5, 8))" in controls
    assert "ARRRRRAA edges 61750" in controls
    assert "('CERT', 3)" in controls
    print("PASS: four-letter rotation, five-token positive bill, direct readbacks")


if __name__ == "__main__":
    main()
