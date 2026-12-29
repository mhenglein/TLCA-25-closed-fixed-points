"""Replay all R27 research inputs with the repository's pinned Lean toolchain."""
import argparse
import ast
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DOC = ROOT / "notes/readings27"
RESULTS = ROOT / "results/readings27"
HERE = ROOT / "experiments/readings27"
DEPS = ["FrontierResearch." + n for n in ("Spectrum", "Guard", "AxisWeight.Guard")]
FLAGS = ["-DwarningAsError=true", "-j1"]


def source(stem):
    pre, body = (DOC / (stem + ".md")).read_text().split("\n```lean\n", 1)
    if not body.endswith("\n```\n") or sha256(body[:-4].encode()).hexdigest() not in pre:
        raise ValueError(stem)
    return body[:-4]


def without(s, a, b):
    return s[:s.index(a)] + s[s.index(b, s.index(a)):]


def inputs():
    # Earlier exact snapshots share their long prefixes with the final inputs.
    final = source("Returns")
    power = without(final, "-- Avoid the unique", "#print axioms even")
    readers = without(power, "def Same", "#print axioms accepted")
    first = readers.replace("opened,sub,sub,cancel", "opened,sub,cancel")
    web = source("Web")
    earlier = without(web, "def emptyEnv", "#print axioms finiteReads")
    blocked = source("Blocked")
    paths = without(blocked, "open Factor Equations", "#print axioms buried")
    path = (paths.replace("OpenLabels.Wait.Zero ", "Zero ")
            .replace("a,b,rfl,br⟩", "a,b,rfl,h⟩").replace("rcases br with", "rcases h with"))
    return dict(ReaderFirst=first, Readers=readers, PowerFirst=power, Returns=final,
                Quotient=source("Quotient"), WebFirst=earlier, Web=web, Path=path, Paths=paths, Blocked=blocked)


def run(cmd, *, cwd=ROOT, data=None, expected=0, env=None):
    child = sp.run(cmd, input=data, cwd=cwd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
    if child.returncode != expected:
        raise RuntimeError(f"{cmd} returned {child.returncode}\n{child.stdout.decode()}")
    return child.stdout


def compare(actual, expected):
    if actual != expected.read_bytes():
        raise ValueError(f"Different output from {expected}\n{actual.decode()}")


def check(name, code, transcript, failed):
    lean = ["lake", "env", "lean", *FLAGS]
    formal = ROOT / "formal"
    log = run(lean + ["--stdin"], data=code, cwd=formal, expected=int(failed))
    if name == "Path":
        log = b"\n".join(line.rstrip() for line in log.split(b"\n"))
    compare(log, transcript)
    if failed:
        if b"error" not in log:
            raise ValueError("Missing diagnostic")
        print("EXPECTED FAIL", name)
        return
    if b"sorryAx" in log or b"axioms" not in log:
        raise ValueError("Unexpected axiom inventory")
    with tempfile.TemporaryDirectory(prefix="readings27-") as d:
        src = Path(d, "ReaderCheck.lean")
        obj = src.with_suffix(".olean")
        src.write_bytes(code)
        compare(run(lean + ["-R", d, "-o", str(obj), str(src)], cwd=formal), transcript)
        if not obj.is_file():
            raise ValueError("No object file")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (d, env.get("LEAN_PATH"))))
        run(["lake", "env", "leanchecker", "ReaderCheck"], cwd=formal, env=env)
    print("PASS stdin, compilation, axiom report and kernel replay", name)


def digest(x):
    return sha256(x).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="build dependencies before replay")
    parser.add_argument("--extract", choices=sorted(inputs()), help="print one exact Lean input and exit")
    args = parser.parse_args()
    codes = inputs()
    if args.extract:
        sys.stdout.write(codes[args.extract])
        return
    if args.build:
        sp.run(["lake", "build", *DEPS], cwd=ROOT / "formal", check=True)
    with (RESULTS / "checksums.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    names = set(codes) | {"literal", "literal_first"}
    if len(rows) != len(names) or {r["input"] for r in rows} != names:
        raise ValueError("Manifest coverage")
    for row in rows:
        name = row["input"]
        result = RESULTS / (name + ".txt")
        failed = name in {"ReaderFirst", "Path", "literal_first"}
        kind = "diagnostic" if failed else ("proof" if name in codes else "control")
        path = HERE / (name + ".py")
        data = codes[name].encode() if name in codes else path.read_bytes()
        if (row["status"] != kind or row["input_sha256"] != digest(data)
                or row["transcript_sha256"] != digest(result.read_bytes())):
            raise ValueError(f"Wrong status or hash for {name}")
        if name in codes:
            check(name, data, result, failed)
            continue
        log = run([sys.executable, "-IB", str(path)], expected=int(failed))
        if failed:
            line = log.splitlines()[-1].decode()
            seq = ast.literal_eval(line.split("allotted steps ")[1])
            if not line.startswith("ValueError:") or seq != ["10"+"1"*k for k in range(128)]:
                raise ValueError("Unexpected contraction sequence")
            log = (f"ValueError after {len(seq)} choices. All paths are 10 followed by "
                   "0 to 127 ones.\n").encode()
        compare(log, result)
        print("EXPECTED FAIL" if failed else "PASS", name)
    print("PASS", len(rows), "runs including 3 expected diagnostics")


if __name__ == "__main__":
    main()
