"""Report the two-operand control in the experiment manifest format."""
import json
from pathlib import Path
import runpy


root = Path(__file__).resolve().parents[1]
fixture = root / "experiments/duplication-groups/operands.py"
result = runpy.run_path(str(fixture), run_name="__main__")["result"]
status = result["status"]
summary = result.get("reason") or "Operand test incomplete"
if status == "PASS":
    expected = root / "results/duplication-groups/operands.json"
    if (json.dumps(result, sort_keys=True) + "\n").encode() == expected.read_bytes():
        summary = "Both orders form one matching seed and none with the other tag"
    else:
        status, summary = "FAIL", "Operand paths differ from the recorded control"
print(json.dumps({"status": status, "summary": summary}, sort_keys=True))
