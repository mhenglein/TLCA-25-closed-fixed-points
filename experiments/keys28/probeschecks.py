"""Replay the closed-probe theorem and the independent tests."""
import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "commands28"))
from feedback import FORMAL, ROOT, run

RESULTS = ROOT / "results/keys28/probes"
DOCS = ROOT / "notes/keys28"
DEPS = [
    "FrontierResearch.AffineIterates", "FrontierResearch.FixedTraces.Pairing",
    "FrontierResearch.FixedTraces.Positions", "FrontierResearch.FixedTraces.Select",
    "FrontierResearch.FixedTraces.Shell", "FrontierResearch.Injective",
    "FrontierResearch.Interpret", "FrontierResearch.PeriodAmplification.Packets",
    "FrontierResearch.Probes", "FrontierResearch.SwapLabels",
]
FENCED = {
    "ClosedKeys", "PShape4", "Scott3", "SameBad",
    "ShapeGap2", "Printer4",
}
FINAL = FENCED | {"InstalledFirst", "LoomNum", "TowerFirst", "ThroughEnd2"}
FAILED = {
    "LoomConclusion", "LoomTrial", "LoomTests2", "LoomTests",
    "LoomCtor", "LoomOpen", "LoomWeave2", "LoomWeave",
    "AllCargo", "GuardedOrbit", "LockedPoint", "ThroughEnd",
    "ThroughStart", "TypedSlot", "JointTrees", "InkSmall2",
    "InkSmall", "PinStart", "KeyType", "KeyFirst",
    "Scott2", "ShapeGap",
}
NO_PRINT = {
    "PShape4", "Scott3", "SameBad", "ShapeGap2",
    "PShape1", "PShape2", "PShape3", "Scott1",
}


def local(name):
    intro, code = (DOCS / (name + ".md")).read_text().split("\n" + chr(96)*3 + "lean\n", 1)
    if not code.endswith("\n" + chr(96)*3 + "\n"):
        raise ValueError(f"{name} source fence")
    code = code[:-4]
    if sha256(code.encode()).hexdigest() not in intro:
        raise ValueError(f"{name} source hash")
    return code


def main_inputs():
    return {k: local(k) for k in sorted(FENCED)}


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
    if b"sorryAx" in log or (b"axioms" not in log and name not in NO_PRINT) or b"error:" in log:
        raise ValueError(f"{name} transcript problem\n{log.decode()}")
    if name not in FINAL:
        print("PASS intermediate stdin", name, flush=True)
        return
    with tempfile.TemporaryDirectory(prefix="checked-keys-") as directory:
        src = Path(directory) / "ClosedProbeCheck.lean"
        obj = src.with_suffix(".olean")
        src.write_bytes(data)
        if run(lean + ["-R", directory, "-o", str(obj), str(src)], env=env) != log:
            raise ValueError("File compilation")
        local = env.copy()
        local["LEAN_PATH"] = os.pathsep.join((directory, env["LEAN_PATH"]))
        run(["leanchecker", "ClosedProbeCheck"], env=local)
    print("PASS stdin, compilation and kernel", name, flush=True)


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
        escaped = RESULTS / (name + ".json")
        if escaped.exists():
            log = json.loads(escaped.read_text()).encode()
        else:
            log = (RESULTS / (name + ".txt")).read_bytes()
        kind = ("diagnostic" if name in FAILED else "kernel" if name in FINAL else "stdin")
        if (row["status"] != kind or row["input_sha256"] != sha256(data).hexdigest()
                or row["transcript_sha256"] != sha256(log).hexdigest()):
            raise ValueError(f"Wrong status or hash for {name}")
        check(name, data, log, env)
    print("PASS", len(rows), "Lean inputs and", len(FINAL), "kernel checks")


if __name__ == "__main__":
    main()
