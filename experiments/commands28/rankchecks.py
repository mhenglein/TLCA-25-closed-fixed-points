"""Replay finite tag supports and unbounded prices in a singleton."""
import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from feedback import FORMAL, ROOT, run, source

RESULTS = ROOT / "results/commands28/finite"
DEPS = ["FrontierResearch.Directed.Separate", "FrontierResearch.Links",
        "FrontierResearch.JoinCost.Delay", "FrontierResearch.LiteralCoverage.Diagonal",
        "FrontierResearch.ZeroReturn.Sequence", "FrontierResearch.JoinCost.Average"]
FINAL = {"Positive", "Exterior", "ExteriorAll", "TopFinal", "TopSpec", "MajControl", "CumControl", "BoundFinal", "WholePair2", "OnlyZero", "PaidOracle"}
FAILED = {"RawHeldBad", "Sealed", "BoundItems", "Barricade", "BoundAvoid", "IndexRaise", "TightRun", "Sparse", "Cap3", "Cap2", "Cap", "WholePair"}


def main_inputs():
    from surfacechecks import main_inputs as prefix
    proof = prefix()["Fee2"] + "\n" + source("Positive")
    return {"Positive": proof, "ExteriorAll": proof + "\n" + source("Exterior")}


def inputs():
    result = main_inputs()
    patches = json.loads((RESULTS / "trials.json").read_text())
    for name, (parent, patches_for_trial) in patches.items():
        lines = result[parent].splitlines(keepends=True)
        for start, end, new in reversed(patches_for_trial):
            lines[start:end] = new
        result[name] = "".join(lines)
    return result


def check(name, data, transcript, env):
    lean = ["lean", "-DwarningAsError=true", "-j1"]
    failed = name in FAILED
    log = run(lean + ["--stdin"], data=data, env=env, expected=int(failed))
    if log != transcript:
        raise ValueError(f"{name} transcript changed\n{log.decode()}")
    if failed:
        if b"error" not in log:
            raise ValueError("Missing diagnostic")
        print("EXPECTED FAIL", name, flush=True)
        return
    if b"sorryAx" in log or b"axioms" not in log or b"error:" in log:
        raise ValueError(f"{name} transcript problem\n{log.decode()}")
    if name not in FINAL:
        print("PASS intermediate stdin", name, flush=True)
        return
    with tempfile.TemporaryDirectory(prefix="checked-finite-") as directory:
        src = Path(directory) / "FiniteCheck.lean"
        obj = src.with_suffix(".olean")
        src.write_bytes(data)
        if run(lean + ["-R", directory, "-o", str(obj), str(src)], env=env) != log:
            raise ValueError("File compilation")
        local = env.copy()
        local["LEAN_PATH"] = os.pathsep.join((directory, env["LEAN_PATH"]))
        run(["leanchecker", "FiniteCheck"], env=local)
    print("PASS stdin, compilation and kernel", name, flush=True)


def fronts(codes, env):
    raw = json.loads((RESULTS / "fronts.json").read_text())
    prefix = codes["Positive"] + "\n"
    if not codes["ExteriorAll"].startswith(prefix):
        raise ValueError("Wrong main prefix")
    body = "import Proved\n\n" + codes["ExteriorAll"][len(prefix):]
    lean = ["lean", "-DwarningAsError=true", "-j1"]
    with tempfile.TemporaryDirectory(prefix="replay-fronts-") as directory:
        src = Path(directory) / "Proved.lean"
        obj = src.with_suffix(".olean")
        src.write_text(codes["Positive"])
        got = run(lean + ["-R", directory, "-o", str(obj), str(src)], env=env)
        if got != (RESULTS / "Positive.txt").read_bytes():
            raise ValueError("Wrong imported module report")
        local = env.copy()
        local["LEAN_PATH"] = os.pathsep.join((directory, env["LEAN_PATH"]))
        for name, (h, patches, t, expected, log) in raw.items():
            lines = body.splitlines(keepends=True)
            for start, end, new in reversed(patches):
                lines[start:end] = new
            data = "".join(lines).encode()
            if sha256(data).hexdigest() != h or sha256(log.encode()).hexdigest() != t:
                raise ValueError(name)
            got = run(lean + ["--stdin"], data=data, env=local, expected=expected)
            if got != log.encode() or bool(expected) != (b"error" in got):
                raise ValueError("Frontend transcript " + name)
            if not expected and b"sorryAx" in got:
                raise ValueError("Placeholder in " + name)
    print("PASS", len(raw), "additional front checks including",
          sum(item[3] for item in raw.values()), "expected diagnostics", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="build dependencies before replay")
    parser.add_argument("--extract", choices=sorted(inputs()), help="print one Lean input and exit")
    args = parser.parse_args()
    codes = inputs()
    if args.extract:
        sys.stdout.write(codes[args.extract])
        return
    if args.build:
        sp.run(["lake", "build", *DEPS], cwd=FORMAL, check=True)
    env = os.environ.copy()
    for key in ["PATH", "LEAN_PATH"]:
        env[key] = run(["lake", "env", "printenv", key]).decode().strip()
    with (RESULTS / "checksums.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    if len(codes) != len(rows) or set(codes) != {r["input"] for r in rows}:
        raise ValueError("Manifest coverage")
    for row in rows:
        name = row["input"]
        data = codes[name].encode()
        if name == "TightRun":
            log = json.loads((RESULTS / "TightRun.json").read_text()).encode()
        else:
            log = (RESULTS / (name + ".txt")).read_bytes()
        kind = ("diagnostic" if name in FAILED else "kernel" if name in FINAL else "stdin")
        if (row["status"] != kind or row["input_sha256"] != sha256(data).hexdigest()
                or row["transcript_sha256"] != sha256(log).hexdigest()):
            raise ValueError(f"Wrong status or hash for {name}")
        check(name, data, log, env)
    fronts(codes, env)
    slow = Path(__file__).with_name("rerank.py")
    if (sha256(slow.read_bytes()).hexdigest() != (RESULTS / "rerank.sha256").read_text().strip()
            or (RESULTS / "rerank.txt").read_bytes() != (RESULTS / "rerank2.txt").read_bytes()):
        raise ValueError("Uncached rank check receipt changed")
    for key in ["ranks", "rerank2"]:
        data = Path(__file__).with_name(key + ".py")
        if sha256(data.read_bytes()).hexdigest() != (RESULTS / (key + ".sha256")).read_text().strip():
            raise ValueError(f"{key} source changed")
        got = sp.check_output([sys.executable, "-IB", str(data)], cwd=ROOT, timeout=160)
        if got != (RESULTS / (key + ".txt")).read_bytes():
            raise ValueError(f"{key} output changed")
        print("PASS exact transcript", key, flush=True)
    print("PASS", len(rows), "Lean inputs and", len(FINAL), "kernel checks")


if __name__ == "__main__":
    main()
