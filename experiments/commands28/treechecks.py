"""Replay the J28 finite controls and the critical tree arguments."""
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

RESULTS = ROOT / "results/commands28/systems"
DEPS = ["FrontierResearch.Contexts", "FrontierResearch.Spectrum"]
FINAL = {"FinitePlus", "Rank", "Redirect", "Real"}


def inputs():
    newest = source("Tables")
    older = (newest.split("/- A miss forces")[0] + "theorem singleton_of_failed_two" +
             newest.split("theorem singleton_of_failed_two")[1])
    older = older.replace("#print axioms FailedLift.bad_parameter\n", "")
    return dict(Finite=older, FinitePlus=newest, Real=source("Obs") + "\n" + source("Dispatch"),
                Rank=source("Rank"), Redirect=source("Redirect"))


def controls():
    for name in ("atoms.txt", "systems.json", "redirect.json", "depth.txt"):
        script = Path(__file__).resolve().with_name(Path(name).stem + ".py")
        child = sp.run([sys.executable, "-IB", str(script)], check=True, cwd=ROOT, stdout=sp.PIPE)
        if child.stdout != (RESULTS / name).read_bytes():
            raise ValueError(f"{name} changed")
        print("PASS", name, flush=True)


def check(name, data, transcript, env):
    lean = ["lean", "-DwarningAsError=true", "-j1"]
    log = run(lean + ["--stdin"], data=data, env=env)
    if log != transcript or b"sorryAx" in log or b"axioms" not in log or b"error:" in log:
        raise ValueError(f"{name} transcript problem\n{log.decode()}")
    if name not in FINAL:
        print("PASS intermediate stdin", name, flush=True)
        return
    with tempfile.TemporaryDirectory(prefix="checked-systems-") as directory:
        src = Path(directory) / "SystemsCheck.lean"
        obj = src.with_suffix(".olean")
        src.write_bytes(data)
        if run(lean + ["-R", directory, "-o", str(obj), str(src)], env=env) != log:
            raise ValueError("File compilation")
        local = env.copy()
        local["LEAN_PATH"] = os.pathsep.join((directory, env["LEAN_PATH"]))
        run(["leanchecker", "SystemsCheck"], env=local)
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
    controls()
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
        kind = "kernel" if name in FINAL else "stdin"
        if (row["status"] != kind or row["input_sha256"] != sha256(data).hexdigest()
                or row["transcript_sha256"] != sha256(log).hexdigest()):
            raise ValueError(f"Wrong status or hash for {name}")
        check(name, data, log, env)
    print("PASS", len(rows), "Lean inputs and", len(FINAL), "kernel checks")


if __name__ == "__main__":
    main()
