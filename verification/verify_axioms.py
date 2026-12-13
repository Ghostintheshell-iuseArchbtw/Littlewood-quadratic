"""Validate a Lean #print axioms transcript against the exact audit declaration list."""
import re
import sys
from pathlib import Path
root = Path(__file__).resolve().parents[1]
expected = re.findall(r"#print axioms\s+(\S+)", (root / "lean/Audit.lean").read_text())
log = Path(sys.argv[1] if len(sys.argv)>1 else root / "lean/AXIOMS.log").read_text()
records = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert len(expected) == 459 and len(set(expected)) == 459, "Unexpected audit inventory"
assert [n for n, _ in records] == expected, "Audit transcript does not match declarations"
allowed = {"propext", "Classical.choice", "Quot.sound"}
used = {a.strip() for _, ax in records for a in ax.split(",") if a.strip()}
assert used <= allowed, f"Unexpected axioms: {used-allowed}"
assert not re.search(r"sorryAx|error:", log), "Invalid audit output"
print(f"Validated {len(records)} distinct audited declarations; axioms: {', '.join(sorted(used))}")
