#!/usr/bin/env python3
"""Verify ALL declared Lean 4.36.0 theorems depend only on {propext, Quot.sound}."""
import re
import subprocess
from pathlib import Path

ALLOWED = {"propext", "Quot.sound"}
lean_dir = Path(__file__).resolve().parent / "ExactMartingale"
declared = set()
for f in sorted(lean_dir.glob("*.lean")):
    if f.name == "AuditAxioms.lean":
        continue
    for m in re.finditer(r"^theorem\s+([A-Za-z0-9_']+)", f.read_text(encoding="utf-8"), re.MULTILINE):
        declared.add(f"ExactMartingale.{m.group(1)}")

proc = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "ExactMartingale/AuditAxioms.lean"],
    capture_output=True,
    text=True,
    check=True,
)
lines = [l.strip() for l in proc.stdout.splitlines() if l.strip()]
audited = set()
for line in lines:
    m = re.match(r"^'([^']+)'", line)
    if not m:
        raise RuntimeError(f"Unexpected line: {line}")
    audited.add(m.group(1))
    if "does not depend on any axioms" in line:
        continue
    if "depends on axioms: [" not in line:
        raise RuntimeError(f"Unexpected axiom line: {line}")
    raw = line.split("[", 1)[1].rsplit("]", 1)[0]
    axs = {x.strip() for x in raw.split(",") if x.strip()}
    bad = axs - ALLOWED
    if bad:
        raise RuntimeError(f"Disallowed axioms {bad} in: {line}")

missing = declared - audited
if missing:
    raise RuntimeError(f"Unaudited theorems: {sorted(missing)}")
if len(audited) != 34:
    raise RuntimeError(f"Expected 34 audited theorems, got {len(audited)}")
print(f"PASS check_axioms.py | {len(audited)}/{len(declared)} declared theorems strictly within {sorted(ALLOWED)} (0 Classical.choice, 0 sorry)")
