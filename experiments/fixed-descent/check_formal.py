"""Replay issue 71 separately from the shared imports and audit inventory."""
from pathlib import Path
import os
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / "formal"
EXPECTED = ROOT / "results/fixed-descent/axioms.txt"


def lake(*args):
    p = subprocess.run(["lake", *args], cwd=FORMAL, text=True,
                       env={**os.environ, "LEAN_NUM_THREADS": "1"},
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout)
    return p.stdout


def main():
    modules, names = [], []
    for path in sorted((FORMAL / "FrontierResearch/FixedDescent").glob("*.lean")):
        mod = "FrontierResearch.FixedDescent." + path.stem
        modules.append(mod)
        for name in re.findall(r"^(?:theorem|def|inductive|abbrev) (\w+)", path.read_text(), re.M):
            names.append(f"{mod}.{name}")
    if not names or len(set(names)) != len(names):
        raise SystemExit("Empty or duplicate declaration list")
    print(lake("env", "lean", "--version").strip(), flush=True)
    lake("build", *("+" + mod for mod in modules))
    with tempfile.TemporaryDirectory() as directory:
        audit = Path(directory) / "Audit.lean"
        audit.write_text("".join(f"import {mod}\n" for mod in modules) +
                         "".join(f"#print axioms {name}\n" for name in names))
        out = lake("env", "lean", "-j", "1", str(audit))
    if out.splitlines() != EXPECTED.read_text().splitlines() or "sorryAx" in out:
        raise SystemExit("Axiom report differs or contains sorryAx\n" + out)
    for mod in modules:
        lake("env", "leanchecker", mod)
    print(f"PASS, {len(names)} declarations and {len(modules)} kernel replays")


if __name__ == "__main__":
    main()
