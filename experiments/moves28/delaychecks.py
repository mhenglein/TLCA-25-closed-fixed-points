"""Replay the exact collapse and the independent delayed family."""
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
sys.path.insert(0, str(Path(__file__).resolve().parent))
from diagonalchecks import main_inputs as diagonal_inputs
from feedback import FORMAL, ROOT, run

RESULTS = ROOT / "results/moves28/late"
DOCS = ROOT / "notes/moves28"
DEPS = [
    "FrontierResearch.Flexible",
    "FrontierResearch.ZeroReturn.Sequence",
    "FrontierResearch.AffineIterates",
    "FrontierResearch.Bohm",
    "FrontierResearch.Factor",
    "FrontierResearch.FixedTraces.Select",
    "FrontierResearch.FixedTraces.Shell",
    "FrontierResearch.Injective",
    "FrontierResearch.Interpret",
    "FrontierResearch.JointImages.Block",
    "FrontierResearch.JointImages.Main",
    "FrontierResearch.JointImages.Test",
    "FrontierResearch.PeriodAmplification.Packets",
    "FrontierResearch.Probes",
]
FINAL = {
    "Contrast12", "Contrast9", "Contrast7", "Contrast5", "Contrast1", "Contrast10",
    "Alpha5", "TwoLook", "Through", "Surjection", "Control", "Scope", "ConfigInput", "InspectFull",
}
FAILED = {
    "Contrast2", "Contrast3", "Contrast4", "Contrast6", "Contrast8", "Contrast11",
    "Alpha1", "Alpha2", "Alpha3", "Alpha4",
    "Through1", "Through2", "Through3", "Through4", "InspectFail",
}


def local(name):
    intro, code = (DOCS / (name + ".md")).read_text().split("\n" + chr(96)*3 + "lean\n", 1)
    if not code.endswith("\n" + chr(96)*3 + "\n"):
        raise ValueError(f"{name} source fence")
    code = code[:-4]
    if sha256(code.encode()).hexdigest() not in intro:
        raise ValueError(f"{name} source hash")
    return code


def alter(parent, instructions):
    lines = parent.splitlines(keepends=True)
    for start, end, new in reversed(instructions):
        lines[start:end] = new
    return "".join(lines)


def main_inputs():
    edits = json.loads((RESULTS / "base.json").read_text())
    alpha = alter(diagonal_inputs()["Diag14"], edits)
    two = local("TwoLook")
    tail = two[two.index("namespace FrontierResearch.PrivateTwoLists"):]
    return {"Contrast12": alpha + tail + local("Contrast12"), "Alpha5": alpha, "TwoLook": two}


def inputs():
    result = main_inputs()
    patches = json.loads((RESULTS / "trials.json").read_text())
    for name, (parent, changes) in patches.items():
        result[name] = alter(result[parent] if parent else "", changes)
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
    if b"sorryAx" in log or (b"axioms" not in log and name != "Through") or b"error:" in log:
        raise ValueError(f"{name} transcript problem\n{log.decode()}")
    if name not in FINAL:
        print("PASS intermediate stdin", name, flush=True)
        return
    with tempfile.TemporaryDirectory(prefix="checked-feedback-") as directory:
        src = Path(directory) / "FeedbackCheck.lean"
        obj = src.with_suffix(".olean")
        src.write_bytes(data)
        if run(lean + ["-R", directory, "-o", str(obj), str(src)], env=env) != log:
            raise ValueError("File compilation")
        local = env.copy()
        local["LEAN_PATH"] = os.pathsep.join((directory, env["LEAN_PATH"]))
        run(["leanchecker", "FeedbackCheck"], env=local)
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
