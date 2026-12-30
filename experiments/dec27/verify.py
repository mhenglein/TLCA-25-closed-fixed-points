"""Validate the December evidence catalog and optionally replay selected controls.

Uses only the Python standard library. The default checks never execute the
archived scripts. --controls selects the pinned, finite examples below.
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
DOC = ROOT / "notes/2026-12-27-evidence"
CODE = ROOT / "experiments/dec27"
ALLOWED = (DOC, CODE, ROOT / "results/dec27", ROOT / "reviews/dec27")
H7 = "hourly/20261227-0728/central"
H8 = "hourly/20261227-0828"
CASES = (
    ("swarm/LB/check.py", None),
    ("swarm/LB/check_v2.py", "swarm/LB/check.txt"),
    ("swarm/B3/recheck-v2.py", "swarm/B3/recheck-v2.log"),
    ("coordinator/no-delay/controls.py", "coordinator/no-delay/controls.log"),
    (H7 + "/replay.py", H7 + "/replay.log"),
    (H7 + "/carry.py", H7 + "/carry.log"),
    (H8 + "/central/check.py", H8 + "/central/check.log"),
    (H8 + "/central/raw.py", H8 + "/central/raw.log"),
    (H8 + "/central/extra.py", H8 + "/central/extra.log"),
    (H8 + "/foldtrace/scott_fold.py", H8 + "/central/scott_fold.confirm"),
    (H8 + "/pendingindex/decorated_pending_index.py", H8 + "/central/decorated_pending_index.confirm"),
)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def catalog():
    with (DOC / "catalog.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    records = {row["source"]: row for row in rows}
    require(len(rows) == len(records) and rows, "missing or duplicate record")
    return records


def path_for(row):
    path = (ROOT / row["path"]).resolve()
    require(any(path.is_relative_to(base) for base in ALLOWED), row["path"])
    return path


def lean_input(row):
    require(row["kind"] == "lean", row["source"])
    block = path_for(row).read_bytes().split(b"\n```lean\n", 1)[1]
    require(block.endswith(b"\n```\n"), row["path"])
    source = block[:-5]
    require(sha256(source).hexdigest() == row["source_sha256"], row["source"])
    return source


def validate(records):
    files = set()
    for name, row in records.items():
        path = path_for(row)
        content = path.read_bytes()
        require(sha256(content).hexdigest() == row["archive_sha256"], row["path"])
        files.add(path)
        if row["change"] == "exact":
            require(row["source_sha256"] == row["archive_sha256"], name)
        if row["kind"] == "lean":
            lean_input(row)
        if row["kind"] == "log":
            tag = f'<a id="{row["fragment"]}"></a>'
            require(tag.encode() in content, name)
        if row["kind"] == "code":
            compile(content, row["path"], "exec")
    counts = dict(sorted(Counter(row["kind"] for row in records.values()).items()))
    print(f"PASS {len(records)} records in {len(files)} distinct files")
    print("Record counts", counts)


def replay(records):
    for source, expected in CASES:
        script = path_for(records[source])
        require(script == CODE / source, source)
        run = subprocess.run(
            [sys.executable, "-EBs", script.name], cwd=script.parent,
            capture_output=True, timeout=180, check=False,
        )
        if expected is None:
            # Failing to load a file, an earlier pin check or a timeout is not
            # the historical capture failure.
            require(run.returncode == 1 and
                    b"assert tree(out)==expected" in run.stderr and
                    run.stderr.rstrip().endswith(b"AssertionError"), source)
            print("EXPECTED FAILURE", source, "original decoder mismatch")
        else:
            require(run.returncode == 0, f"{source} exited {run.returncode}")
            digest = sha256(run.stdout).hexdigest()
            require(digest == records[expected]["source_sha256"], source + " output changed")
            print("MATCH", source, digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--controls", action="store_true", help="run eleven bounded checks")
    mode.add_argument("--source", metavar="NAME", help="emit one original Lean input by catalog name")
    args = parser.parse_args()
    records = catalog()
    if args.source:
        sys.stdout.buffer.write(lean_input(records[args.source]))
    else:
        validate(records)
        if args.controls:
            replay(records)
