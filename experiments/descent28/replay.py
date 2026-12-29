"""Reproduce all S28 checks including the early failures."""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DOC = ROOT / "notes/descent28"
RESULTS = ROOT / "results/descent28"
FORMAL = ROOT / "formal"
DEPS = ["FrontierResearch.RepresentedActions.Range", "FrontierResearch.Spectrum",
        "FrontierResearch.OpenLabels.Wait", "FrontierResearch.AnchorRows.Alternatives"]
FAILED = {"Initial", "FirstRows", "FirstModel", "Issue"}
CONTROLS = ("controls",)


def source(name):
    intro, code = (DOC / (name + ".md")).read_text().split("\n```lean\n", 1)
    if not code.endswith("\n```\n"):
        raise ValueError("Malformed source")
    code = code[:-4]
    if sha256(code.encode()).hexdigest() not in intro:
        raise ValueError(name + " checksum")
    return code


def inputs():
    pull = source("Pull")
    binders = pull[:pull.index("/- Append after Selective")]
    initial = (binders[:binders.index("omit rgn\ndef Fixed")] +
               "end Selective\n#print axioms Selective.reflect\n").replace(
        "descend {a b X Y R}", "descend")
    compass = source("Compass")
    first = compass.replace(
        "A sufficient uniform reduction-size test. With valid B labels\n"
        "    the repair condition is vacuous whenever the outputs differ.",
        "A sufficient (not necessary) uniform reduction-size test.")
    color = first[:first.index("#print axioms TwoCommands.earlier")].rstrip() + (
        "\n#print axioms TwoCommands.earlier\n")
    other = first[:first.index("/- A stronger printing premise")]
    rows = first[:first.index("#print axioms TwoCommands.injective")].rstrip() + (
        "\n#print axioms TwoCommands.injective\n")
    early = rows.replace("left {Y : Closed}", "left {Y}").replace("right {Y : Closed}", "right {Y}")
    model = source("Model")
    lint = (model[:model.index("#print axioms")].replace("theorem data :", "def data :")
            .replace("theorem collapse :", "example :").replace("theorem walked :", "example :"))
    index = compass + source("Schedule")
    front = '  | (_+1,true) => b'
    old = index.replace(front + chr(10), '').replace('  | (n+3,false)', front + chr(10) + '  | (n+3,false)')
    start = old.index("        generalize h : s.jobs k = v",old.index("theorem exposed (k"))
    stop = old.index("        | skip",start)
    issue = old[:start] + "        cases s.valid k with" + chr(10) + old[stop:]
    return dict(Issue=issue, Index=index, Initial=initial, Binders=binders, Pull=pull,
                FirstRows=early, RowsCore=rows, OtherCommands=other,
                InitialColor=color, FullTest=first, Compass=compass,
                FirstModel=lint, Model=model, Pending=source("Pending"),
                Dispatch=source("Dispatch"))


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
    if b"sorryAx" in log or b"axioms" not in log or b"error:" in log:
        raise ValueError("Axiom report")
    with tempfile.TemporaryDirectory(prefix="descent28-") as d:
        src = Path(d, "DescentCheck.lean")
        obj = src.with_suffix(".olean")
        src.write_bytes(data)
        if run(lean + ["-R", d, "-o", str(obj), str(src)]) != log or not obj.is_file():
            raise ValueError("File compilation")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (d, env.get("LEAN_PATH"))))
        run(["lake", "env", "leanchecker", "DescentCheck"], env=env)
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
        path = ROOT / "experiments/descent28" / (name + ".py")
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
