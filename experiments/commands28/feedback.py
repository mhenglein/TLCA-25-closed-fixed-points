"""Replay the J28 feedback arguments and their archived failed inputs."""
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
RESULTS = ROOT / "results/commands28/feedback"
FORMAL = ROOT / "formal"
DEPS = ["FrontierResearch.RepresentedActions.Range", "FrontierResearch.JointImages.Rows",
        "FrontierResearch.Injective", "FrontierResearch.AllPoints"]
FAILED = {"AllTags", "Roots", "Forever"}
KERNELS = {"Extra", "Shape", "Rays", "Lasting"}


def source(name):
    intro, code = (DOC / (name + ".md")).read_text().split("\n" + chr(96)*3 + "lean\n", 1)
    if not code.endswith("\n" + chr(96)*3 + "\n"):
        raise ValueError(f"{name} source fence")
    code = code[:-4]
    if sha256(code.encode()).hexdigest() not in intro:
        raise ValueError(f"{name} source hash")
    return code


def inputs():
    shape = source("Shape")
    early = shape.split("-- Sanity control")[0] + "#print axioms fixedTail" + (
        shape.split("#print axioms fixedTail")[1].replace("#print axioms projectionControl\n", ""))
    parts = source("Parameters").split("namespace Flyback")
    assert len(parts) == 5
    fb = "\n" + shape.split("\n", 1)[1] + "\n"
    flight, moving, compl, rays = (
        source("Power") + fb + "namespace Flyback".join(parts[:k]) for k in range(2, 6))
    all_tags = moving.replace("{R : Closed} (l : Red (run b", "(l : Red (run b")
    main = source("Lasting")
    begin = "import FrontierResearch.Generator\nimport FrontierResearch.Injective\n\n"
    sections = main.split("namespace Permanent")
    assert len(sections) == 4
    guarded = begin + "namespace Permanent".join(sections[:3])
    roots = begin + "namespace Permanent".join(sections[:2])
    roots = (roots.replace("@start u h", "@start _ u h")
             .replace("  induction s generalizing q with\n  | @start", "  induction s with\n  | @start"))
    lasting = ("import FrontierResearch.AllPoints\nimport FrontierResearch.Injective\n" + fb + main)
    forever = (lasting.replace(":= ih _ rfl", ":= ih rfl")
               .replace("(Beta.app (Beta.app .refl e.symm) .refl).trans g",
                        "(Spectrum.fixedCongr (.app .refl e) .refl).mp g")
               .replace("  have b : Beta (box z w) (box z k) := boxCongr .refl (e.symm.trans (m _ _ f))\n"
                        "  exact (Beta.app .refl b.symm).trans (f.trans b)",
                        "  exact (Spectrum.fixedCongr .refl (boxCongr .refl (e.symm.trans (m _ _ f)))).mp f"))
    return dict(Projection=early, Shape=shape, Extra=source("Diagonal"), Flight=flight,
                AllTags=all_tags, Moving=moving, Compl=compl, Rays=rays,
                Roots=roots, Guarded=guarded, Forever=forever, Lasting=lasting)


def run(cmd, *, data=None, expected=0, env=None):
    child = sp.run(cmd, input=data, cwd=FORMAL, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
    if child.returncode != expected:
        raise RuntimeError(f"{cmd} returned {child.returncode}\n{child.stdout.decode()}")
    return child.stdout


def check(name, data, transcript, env):
    failed = name in FAILED
    lean = ["lean", "-DwarningAsError=true", "-j1"]
    log = run(lean + ["--stdin"], data=data, expected=int(failed), env=env)
    if log != transcript:
        raise ValueError(f"{name} transcript changed\n{log.decode()}")
    if failed:
        if b"error" not in log:
            raise ValueError("No diagnostic")
        print("EXPECTED FAIL", name, flush=True)
        return
    if b"sorryAx" in log or (b"axioms" not in log and name != "Extra") or b"error:" in log:
        raise ValueError("Unexpected dependencies or errors")
    if name not in KERNELS:
        print("PASS intermediate stdin", name, flush=True)
        return
    with tempfile.TemporaryDirectory(prefix="checked-feedback-") as d:
        src = Path(d) / "FeedbackCheck.lean"
        obj = src.with_suffix(".olean")
        src.write_bytes(data)
        if run(lean + ["-R", d, "-o", str(obj), str(src)], env=env) != log or not obj.is_file():
            raise ValueError("File compilation")
        local = env.copy()
        local["LEAN_PATH"] = os.pathsep.join((d, env["LEAN_PATH"]))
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
    # Ask Lake once for the configured binaries and import paths.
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
        kind = "diagnostic" if name in FAILED else ("kernel" if name in KERNELS else "stdin")
        if (row["status"] != kind or row["input_sha256"] != sha256(data).hexdigest()
                or row["transcript_sha256"] != sha256(log).hexdigest()):
            raise ValueError(f"Wrong status or hash for {name}")
        check(name, data, log, env)
    print("PASS", len(rows), "runs including", len(FAILED), "expected diagnostics")


if __name__ == "__main__":
    main()
