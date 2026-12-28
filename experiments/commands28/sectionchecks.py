"""Replay the J28 section and wrapper calculations."""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from feedback import FORMAL, ROOT, run, source

RESULTS = ROOT / "results/commands28/sections"
DEPS = ["FrontierResearch.ClosedChoices.Main", "FrontierResearch.JointImages.Test",
        "FrontierResearch.Injective"]
FINAL = {"NoFamily", "Together", "Wrapped", "OnImage", "Domain"}


def inputs():
    first = source("FirstFamily")
    whole = source("ExactFamily")
    old = whole.replace("  simp only [sub, up, plug]", "  simp only [readApply, sub, up, plug]", 1)
    for name in ("selector", "rowMap"):
        old = old.replace("  simp only [sub, plug, Injective.subBox, cancel]",
                          "  simp only [" + name + ", sub, up, plug, Injective.subBox, cancel]", 1)
    for name in ("frameClass", "cwrapFrame"):
        old = old.replace("  simp only [sub, up, plug, Injective.subBox]",
                          "  simp only [" + name + ", sub, up, plug, Injective.subBox, ren]", 1)
    old = old.replace("#print axioms wrapped_lift_all\nend J28Wrapped\n", "")
    select = source("Selector")
    joined = (source("Shape") + "\n" + select.split("\n", 1)[1] + "\n" + source("Selection"))
    early = joined.split("/- The point need")[0].rstrip() + "\n"
    return dict(NoCancel=first.replace("  rw [cancel]\n", ""), NoFamily=first, ImageTrials=old,
                ExactFamily=whole, Together=whole + "\n" + source("Together"),
                Selector=select, Wrapped=source("DoubleMarker"), Force=early, OnImage=joined,
                Domain=source("Domain"))


def check(name, data, transcript, env):
    lean = ["lean", "-DwarningAsError=true", "-j1"]
    if name == "ImageTrials":
        lean.remove("-DwarningAsError=true")
    log = run(lean + ["--stdin"], data=data, expected=int(name == "NoCancel"), env=env)
    if log != transcript:
        raise ValueError(f"{name} transcript changed\n{log.decode()}")
    if name == "NoCancel":
        if b"error: Type mismatch" not in log:
            raise ValueError("Missing negative control")
        print("EXPECTED FAIL", name, flush=True)
        return
    if name == "ImageTrials" and log.count(b"warning:") != 9:
        raise ValueError("Expected historical warnings")
    if b"sorryAx" in log or b"error:" in log:
        raise ValueError(f"{name} transcript problem\n{log.decode()}")
    if name not in FINAL:
        print("PASS intermediate stdin", name, flush=True)
        return
    with tempfile.TemporaryDirectory(prefix="checked-sections-") as directory:
        src = Path(directory) / "SectionsCheck.lean"
        obj = src.with_suffix(".olean")
        src.write_bytes(data)
        if run(lean + ["-R", directory, "-o", str(obj), str(src)], env=env) != log:
            raise ValueError("File compilation")
        local = env.copy()
        local["LEAN_PATH"] = os.pathsep.join((directory, env["LEAN_PATH"]))
        run(["leanchecker", "SectionsCheck"], env=local)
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
        kind = ("diagnostic" if name == "NoCancel" else "kernel" if name in FINAL else "stdin")
        if (row["status"] != kind or row["input_sha256"] != sha256(data).hexdigest()
                or row["transcript_sha256"] != sha256(log).hexdigest()):
            raise ValueError(f"Wrong status or hash for {name}")
        check(name, data, log, env)
    print("PASS", len(rows), "Lean inputs and", len(FINAL), "kernel checks")


if __name__ == "__main__":
    main()
