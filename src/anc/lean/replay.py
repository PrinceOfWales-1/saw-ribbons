"""Replay the formal parts using the specified Lean release, with no dependencies beyond Std."""
from pathlib import Path
import subprocess
import re

here = Path(__file__).resolve().parent

def run(*args):
    result = subprocess.run(args, cwd=here, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", errors="replace")
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout

version = run("lean", "--version")
if "version 4.37.0," not in version:
    raise SystemExit("Use the pinned Lean toolchain for this replay.")
expected = {
    "Transfer.lean": ["Ribbon.differenceCutoff", "Ribbon.endpointOrder", "Ribbon.eulerQuadratic"],
    "Elimination.lean": ["Ribbon.noFive", "Ribbon.Grid.noFiveRibbon", "Ribbon.Grid.notchClassification",
                         "Ribbon.Grid.notchCount", "Ribbon.Grid.forcedSlot"]
}
for filename, theorems in expected.items():
    log = run("lean", "-DwarningAsError=true", filename)
    checked = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",log)
    if [th for th,_ in checked] != theorems:
        raise SystemExit("Missing axiom report in "+filename)
    for th,axioms in checked:
        if set(axioms.split(", ")) - {"Classical.choice", "propext", "Quot.sound"}:
            raise SystemExit("Unexpected axiom dependency in "+th)
print("PASS. Eight named results checked. The full ribbon theorem is outside this replay.")
