"""Reproduce all E28 checks including the early failures."""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DOC = ROOT / "notes/codes28"
RESULTS = ROOT / "results/codes28"
FORMAL = ROOT / "formal"
DEPS = ["FrontierResearch.Relevant", "FrontierResearch.Injective", "FrontierResearch.Contexts",
        "FrontierResearch.OpenLabels.Wait"]
FAILED = {"Size", "Field", "Offset", "Binders", "Unused"}
CONTROLS = ("macro", "controls")


def source(name):
    intro, code = (DOC / (name + ".md")).read_text().split("\n```lean\n", 1)
    if not code.endswith("\n```\n"):
        raise ValueError("Malformed source")
    code = code[:-4]
    if sha256(code.encode()).hexdigest() not in intro:
        raise ValueError(name + " checksum")
    return code


def inputs():
    code = source("Probe")
    base = code[:code.index("theorem codedRay")] + code[code.index("#print axioms shown"):]
    field = base.replace("rw [Rigid.eq (immobile n) r] at l", "cases (immobile n).eq r")
    size = code[:code.index("\ndef plugReader")].replace(
        "rw [p,Z,markRen]; exact Nat.le_refl _", "rw [p,Z,markRen]")
    anchor = source("Anchor")
    two = anchor[:anchor.index("-- Eliminate fixed codes")] + anchor[anchor.index("#print axioms misses"):]
    offset = anchor.replace("    change Beta (v (a+b+i)) (C ·ₗ z) at e\n", "")
    depth = source("Depth")
    unused = depth.replace("omit d in\n", "").replace("clean (d.paths", "clean d (d.paths")
    binders = (unused.replace("stay (x : α)", "stay (x)")
               .replace("{x y : α} :", "{x y} :").replace("{x y z : α} :", "{x y z} :"))
    return dict(Size=size, Field=field, Recovery=base, Probe=code, Two=two,
                Offset=offset, Anchor=anchor, Binders=binders, Unused=unused, Depth=depth,
                Shape=source("Shape"))


def run(cmd, *, data=None, expected=0, env=None):
    child = sp.run(cmd, input=data, cwd=FORMAL, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
    if child.returncode != expected:
        raise RuntimeError(f"{cmd} returned {child.returncode}\n{child.stdout.decode()}")
    return child.stdout


def check(name, data, transcript):
    failed = name in FAILED
    lean = ["lake", "env", "lean", "-DwarningAsError=true", "-j1"]
    log = run(lean + ["--stdin"], data=data, expected=int(failed))
    if log != transcript:
        raise ValueError(f"{name} transcript changed\n{log.decode()}")
    if failed:
        if b"error" not in log:
            raise ValueError("No diagnostic")
        print("EXPECTED FAIL", name)
        return
    if b"sorryAx" in log or b"axioms" not in log:
        raise ValueError("Axiom report")
    with tempfile.TemporaryDirectory(prefix="codes28-") as d:
        src = Path(d, "ProbeCheck.lean")
        obj = src.with_suffix(".olean")
        src.write_bytes(data)
        if run(lean + ["-R", d, "-o", str(obj), str(src)]) != log or not obj.is_file():
            raise ValueError("File compilation")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (d, env.get("LEAN_PATH"))))
        run(["lake", "env", "leanchecker", "ProbeCheck"], env=env)
    print("PASS stdin, compilation, axiom report and kernel replay", name)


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
        sp.run(["lake", "build", *DEPS], cwd=FORMAL, check=True)
    with (RESULTS / "checksums.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    names = set(codes) | set(CONTROLS)
    if len(names) != len(rows) or names != {r["input"] for r in rows}:
        raise ValueError("Manifest coverage")
    for row in rows:
        name = row["input"]
        path = ROOT / "experiments/codes28" / (name + ".py")
        data = codes[name].encode() if name in codes else path.read_bytes()
        log = (RESULTS / (name + ".txt")).read_bytes()
        kind = "diagnostic" if name in FAILED else ("proof" if name in codes else "control")
        if (row["status"] != kind or row["input_sha256"] != sha256(data).hexdigest()
                or row["transcript_sha256"] != sha256(log).hexdigest()):
            raise ValueError(f"Wrong status or hash for {name}")
        if name in codes:
            check(name, data, log)
        else:
            if run([sys.executable, "-IB", str(path)]) != log:
                raise ValueError(f"{name} control changed")
            print("PASS", name)
    print("PASS", len(rows), "runs including", len(FAILED), "expected diagnostics")


if __name__ == "__main__":
    main()
