"""Reproduce all J28 checks including the early failures."""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DOC = ROOT / "notes/commands28"
RESULTS = ROOT / "results/commands28"
FORMAL = ROOT / "formal"
DEPS = ["FrontierResearch.RepresentedActions.Range", "FrontierResearch.JointImages.Rows",
        "FrontierResearch.Contexts", "FrontierResearch.Spectrum"]
FAILED = {"Tags", "Trial", "Rich", "Universal", "TryTwo", "WitnessLinter"}
CONTROLS = ()


def source(name):
    intro, code = (DOC / (name + ".md")).read_text().split("\n```lean\n", 1)
    if not code.endswith("\n```\n"):
        raise ValueError("Malformed source")
    code = code[:-4]
    if sha256(code.encode()).hexdigest() not in intro:
        raise ValueError(name + " checksum")
    return code


def inputs():
    power = source("Power")
    parts = power.split("namespace AtCommand")
    assert len(parts) == 5
    seed, lift, total = ("namespace AtCommand".join(parts[:i]) for i in [2, 3, 4])
    rich = lift.replace("cancel,subBox,Test.raw", "cancel,subBox,raw")
    trial = rich.replace("z k R H", "z k w R H")
    universal = total.replace("fun x y g => ((h.collision u u x y)", "fun x y g => ((h.collision _ _ _ _)")
    trytwo = total + power[len(total):].replace("Histories Recurrence", "Histories Stages Recurrence")
    text = (ROOT / "reviews/commands28/checks.md").read_text()
    witness, conflict = (chunk.split("EOF", 1)[0] for chunk in text.split("<<'EOF'" + chr(10))[1:])
    bits = source("Obs")
    tags = bits.replace("  unfold f Factor.K at eq" + chr(10), "")
    obs = bits[:bits.index("#print axioms J28.impossible")] + "#print axioms J28.impossible" + chr(10)
    tagged = obs[obs.index("import FrontierResearch.Spectrum"):obs.index("/- The Boolean separator")]
    if sha256(tagged.encode()).hexdigest() not in (DOC / "Obs.md").read_text():
        raise ValueError("Tagged checksum")
    return dict(Tagged=tagged, Obs=obs, Tags=tags, Bits=bits, Seed=seed, Trial=trial, Rich=rich, Lift=lift,
                Universal=universal, Total=total, TryTwo=trytwo, Power=power,
                WitnessLinter=witness, Witness=witness.replace("(assign :", "(_assign :"),
                Conflict=conflict)


def run(cmd, *, data=None, expected=0, env=None):
    child = sp.run(cmd, input=data, cwd=FORMAL, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
    if child.returncode != expected:
        raise RuntimeError(f"{cmd} returned {child.returncode}\n{child.stdout.decode()}")
    return child.stdout


def check(name, data, transcript):
    failed = name in FAILED
    lean = ["lake", "env", "lean", "-DwarningAsError=true", "-j1"]
    log = run(lean + ["--stdin"], data=data, expected=int(failed))
    # Make the two literal spaces in blank diagnostic lines visible.
    if failed:
        log = log.replace(b"  " + bytes([10]), b"<two spaces>" + bytes([10]))
    if log != transcript:
        raise ValueError(f"{name} transcript changed\n{log.decode()}")
    if failed:
        if b"error" not in log:
            raise ValueError("No diagnostic")
        print("EXPECTED FAIL", name)
        return
    if b"sorryAx" in log or (b"axioms" not in log and name != "Tagged") or b"error:" in log:
        raise ValueError("Axiom report")
    with tempfile.TemporaryDirectory(prefix="commands28-") as d:
        src = Path(d, "CommandCheck.lean")
        obj = src.with_suffix(".olean")
        src.write_bytes(data)
        if run(lean + ["-R", d, "-o", str(obj), str(src)]) != log or not obj.is_file():
            raise ValueError("File compilation")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (d, env.get("LEAN_PATH"))))
        run(["lake", "env", "leanchecker", "CommandCheck"], env=env)
    print("PASS stdin, compilation and kernel replay", name)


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
        path = ROOT / "experiments/commands28" / (name + ".py")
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
