"""Replay the J28 comparison, seed and simultaneous substitution calculations."""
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

RESULTS = ROOT / "results/commands28/inert"
DEPS = ["FrontierResearch.ClosedChoices.Main", "FrontierResearch.Generator",
        "FrontierResearch.ZeroReturn.Sequence", "FrontierResearch.Shorten",
        "FrontierResearch.Stages", "FrontierResearch.Injective"]
FINAL = {"Three", "Radius", "InertTwo", "InImage"}
FAILED = {"SeedOne", "SeedShape", "SeedMany", "Pairs", "PairOK", "TrueTwo"}


def body(text):
    return text[text.index("namespace"):]


def main_inputs():
    short = source("Swap")
    fork = short + "\n" + source("Variants")
    three = (fork + "\n" + source("Shape").split("\n", 1)[1] + "\n" +
             source("Selector").split("\n", 1)[1] + "\n" + source("Counts"))
    base = source("Normal")
    single = base + "\n" + source("Single")
    transfer = base + "\n" + source("Simultaneous")
    head = base[:base.index("namespace")]
    installed = (head + source("ExactFamily") + "\n" + source("Together") +
                 "\n" + body(transfer) + "\n" + source("Installed"))
    return dict(Bare=short, Fork=fork, Three=three, Radius=source("Radius"),
                SeedSeparation=base, InertTwo=single, Transfer=transfer, InImage=installed)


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
    if b"sorryAx" in log or (b"axioms" not in log and name != "Radius") or b"error:" in log:
        raise ValueError(f"{name} transcript problem\n{log.decode()}")
    if name not in FINAL:
        print("PASS intermediate stdin", name, flush=True)
        return
    with tempfile.TemporaryDirectory(prefix="checked-inert-") as directory:
        src = Path(directory) / "InertCheck.lean"
        obj = src.with_suffix(".olean")
        src.write_bytes(data)
        if run(lean + ["-R", directory, "-o", str(obj), str(src)], env=env) != log:
            raise ValueError("File compilation")
        local = env.copy()
        local["LEAN_PATH"] = os.pathsep.join((directory, env["LEAN_PATH"]))
        run(["leanchecker", "InertCheck"], env=local)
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
        log = (RESULTS / (name + ".txt")).read_bytes()
        if name == "TrueTwo":
            log = log.replace(b"\n[2 spaces]\n", b"\n  \n")
        kind = ("diagnostic" if name in FAILED else "kernel" if name in FINAL else "stdin")
        if (row["status"] != kind or row["input_sha256"] != sha256(data).hexdigest()
                or row["transcript_sha256"] != sha256(log).hexdigest()):
            raise ValueError(f"Wrong status or hash for {name}")
        check(name, data, log, env)
    print("PASS", len(rows), "Lean inputs and", len(FINAL), "kernel checks")


if __name__ == "__main__":
    main()
