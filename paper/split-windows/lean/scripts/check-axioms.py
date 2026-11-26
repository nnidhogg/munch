#!/usr/bin/env python3
"""Fail unless the audit output lists every indexed theorem with no axiom beyond the three allowed."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    log = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
    index = (ROOT / "COVERAGE.md").read_text(encoding="utf-8")
    names = re.findall(r"^\| [^|]+ \| [^|]* \| `([^`]+)` *\|", index, re.M)
    seen = {}
    for match in re.finditer(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.M):
        seen[match[1]] = {axiom.strip() for axiom in match[2].split(",") if axiom.strip()}
    for match in re.finditer(r"^'([^']+)' does not depend on any axioms", log, re.M):
        seen[match[1]] = set()
    failures = []
    for name in names:
        full = "SplitWindows.Manuscript." + name
        if full not in seen:
            failures.append(f"{full}: not in the audit output")
        elif seen[full] - ALLOWED:
            failures.append(f"{full}: {sorted(seen[full] - ALLOWED)}")
    if len(seen) != len(names):
        failures.append(f"{len(seen)} audited theorems but {len(names)} indexed")
    if not re.search(r"sweep: \d+ declarations, no other axiom", log):
        failures.append("the sweep over all declarations did not pass")
    if "error" in log:
        failures.append("the audit output contains an error")
    if failures:
        sys.exit("axioms: " + "; ".join(failures))
    print(f"axioms: {len(names)} manuscript theorems, only propext, Classical.choice, Quot.sound")


if __name__ == "__main__":
    main()
