"""Check issue 80's exact statements and axiom lists, then replay the modules."""
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / "formal"
PROOFS = FORMAL / "FrontierResearch/DuplicationGroups"
REPORT = ROOT / "results/duplication-groups/declarations.txt"


def lake(*args):
    p = subprocess.run(["lake", *args], cwd=FORMAL, text=True,
                       env={**os.environ, "LEAN_NUM_THREADS": "1"},
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout)
    return p.stdout


def declarations():
    modules, names = [], []
    for path in sorted(PROOFS.glob("*.lean")):
        mod = "FrontierResearch.DuplicationGroups." + path.stem
        modules.append(mod)
        for name in re.findall(r"^(?:theorem|def|inductive|structure) (\w+)", path.read_text(), re.M):
            names.append(f"{mod}.{name}")
    if not names or len(names) != len(set(names)):
        raise SystemExit("Empty or duplicate declaration list")
    return modules, names


def readback(modules, names):
    with tempfile.TemporaryDirectory() as tmp:
        audit = Path(tmp) / "Scope.lean"
        audit.write_text("".join(f"import {mod}\n" for mod in modules) +
                         "".join(f"#check {n}\n#print axioms {n}\n" for n in names))
        return lake("env", "lean", "-j", "1", str(audit))


def main():
    modules, names = declarations()
    version = lake("env", "lean", "--version").strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise SystemExit(f"Unexpected Lean version {version}")
    print(version, flush=True)
    lake("build", *("+" + mod for mod in modules))
    out = readback(modules, names)
    if out != REPORT.read_text() or "sorryAx" in out:
        raise SystemExit("Type or axiom mismatch, or sorryAx present")
    for name in names:
        match = re.search(rf"^'{re.escape(name)}' (?:does not depend on any axioms|"
                          r"depends on axioms: \[([^\]]*)\])$", out, re.M)
        if not match or (match.group(1) and
                         set(match.group(1).split(", ")) - {"propext", "Quot.sound", "Classical.choice"}):
            raise SystemExit(f"Unexpected axiom report for {name}")
    for mod in modules:
        lake("env", "leanchecker", mod)
    print(f"PASS, {len(names)} exact declaration checks and {len(modules)} kernel replays")


if __name__ == "__main__":
    main()
