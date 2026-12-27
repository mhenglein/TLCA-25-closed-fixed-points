"""Replay the W27 controls, including failures, using Python 3.12 and Lean 4.33.1."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DOC = ROOT / "notes/wave27"
RESULTS = ROOT / "results/wave27"
HERE = ROOT / "experiments/wave27"
DEPS = ["FrontierResearch." + n for n in ("Injective", "Guard", "Spectrum", "Relevant")]
FAILED = {"StageFirst", "DiagonalFirst", "Probe"}
FLAGS = ["-DwarningAsError=true", "-j1"]


def run(cmd, *, cwd=ROOT, data=None, expected=0, env=None):
    child = sp.run(cmd, input=data, cwd=cwd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
    if child.returncode != expected:
        raise RuntimeError(f"{cmd} returned {child.returncode}\n{child.stdout.decode()}")
    return child.stdout


def compare(actual, expected):
    if actual != expected.read_bytes():
        raise ValueError(f"Different output from {expected}\n{actual.decode()}")


def check(doc, code, transcript):
    failed = doc.stem in FAILED
    lean = ["lake", "env", "lean", *FLAGS]
    formal = ROOT / "formal"
    log = run(lean + ["--stdin"], data=code, cwd=formal, expected=int(failed))
    compare(log, transcript)
    if failed:
        if b"error" not in log:
            raise ValueError("Missing diagnostic")
        print("EXPECTED FAIL", doc.stem)
        return
    if b"sorryAx" in log or b"axioms" not in log:
        raise ValueError("Unexpected axiom inventory")
    with tempfile.TemporaryDirectory(prefix="wave27-") as d:
        src = Path(d, "WaveCheck.lean")
        obj = src.with_suffix(".olean")
        src.write_bytes(code)
        compare(run(lean + ["-R", d, "-o", str(obj), str(src)], cwd=formal), transcript)
        if not obj.is_file():
            raise ValueError("No object file")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (d, env.get("LEAN_PATH"))))
        run(["lake", "env", "leanchecker", "WaveCheck"], cwd=formal, env=env)
    print("PASS stdin, compilation, axiom report and kernel replay", doc.stem)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="build the imported library first")
    args = parser.parse_args()
    if args.build:
        sp.run(["lake", "build", *DEPS], cwd=ROOT / "formal", check=True)
    records = []
    for path in sorted(HERE.glob("*/*.py")):
        result = RESULTS / path.parent.name / (path.stem + ".txt")
        compare(run([sys.executable, "-IB", str(path)]), result)
        records.append((path.relative_to(ROOT), path.read_bytes(), result))
        print("PASS exact transcript", path.stem)
    diagnostics = set()
    for doc in sorted(DOC.glob("*/*.md")):
        pre, marker, body = doc.read_bytes().partition(b"\n```lean\n")
        if not marker:
            continue
        if not body.endswith(b"\n```\n"):
            raise ValueError(doc)
        code = body[:-4]
        if sha256(code).hexdigest().encode() not in pre:
            raise ValueError(f"Lean source hash mismatch in {doc}")
        result = RESULTS / doc.parent.name / (doc.stem + ".txt")
        check(doc, code, result)
        if doc.stem in FAILED:
            diagnostics.add(doc.stem)
        records.append((doc.relative_to(ROOT), code, result))
    if diagnostics != FAILED or {r for _, _, r in records} != set(RESULTS.glob("*/*.txt")):
        raise ValueError("Unexpected transcript inventory")
    manifest = "source\tinput_sha256\ttranscript\toutput_sha256\n"
    for src, data, result in records:
        manifest += (f"{src}\t{sha256(data).hexdigest()}\t{result.relative_to(ROOT)}\t"
                     f"{sha256(result.read_bytes()).hexdigest()}\n")
    compare(manifest.encode(), RESULTS / "checksums.tsv")
    print("PASS", len(records), "experiments including", len(diagnostics), "expected failures")


if __name__ == "__main__":
    main()
