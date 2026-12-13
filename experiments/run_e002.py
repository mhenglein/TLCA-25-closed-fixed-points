"""Keep the original E002 line and add a verdict for the manifest reader."""
import json
from pathlib import Path
import runpy


root = Path(__file__).resolve().parents[1]
control = root / "experiments/duplication-groups/control.py"
result = runpy.run_path(str(control), run_name="__main__")["result"]
status = result["status"]
summary = result.get("reason") or "E002 did not complete"
if status == "PASS":
    recorded = root / "results/duplication-groups/control.json"
    if (json.dumps(result, sort_keys=True) + "\n").encode() != recorded.read_bytes():
        status, summary = "FAIL", "E002 differs from the recorded controls"
    else:
        summary = "Five supply paths, binder counts and negative controls match the record"
print(json.dumps({"status": status, "summary": summary}, sort_keys=True))
