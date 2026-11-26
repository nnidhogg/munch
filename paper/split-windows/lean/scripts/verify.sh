#!/bin/sh
# Hash the inputs, scan the sources, build, lint, check the axioms and record the statements. Exits
# nonzero on any failure.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
sources="SplitWindows.lean $(ls SplitWindows/*.lean | LC_ALL=C sort)"

# 1. The inputs this run verifies: this project's, and the input record of the split-points project it builds on.
sha256sum lean-toolchain lakefile.toml lake-manifest.json $sources ../../split-points/lean/checks/inputs.sha256 \
  > checks/inputs.sha256
echo "inputs: $(wc -l < checks/inputs.sha256) files hashed"

# 2. No placeholder, no declared axiom, no escape from the kernel, in code or in comments.
if grep -nwE 'sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|partial def|opaque' $sources; then
  echo "scan: an excluded word (sorry, axiom, native_decide, ...) appears above" >&2
  exit 1
fi
echo "scan: clean"

# 3. The coverage index and the audit file are the ones the manuscript file generates.
python3 scripts/coverage.py --check

# 4. Build, with every warning an error; mathlib's syntax linters run here, set in lakefile.toml.
lake build --wfail > checks/build.log 2>&1 || { tail -n 40 checks/build.log >&2; exit 1; }
tail -n 1 checks/build.log

# 5. Batteries' environment linters over every declaration and mathlib's text linters over every module.
lake env lean Lint.lean > checks/lint.log 2>&1 || { cat checks/lint.log >&2; exit 1; }
tail -n 1 checks/lint.log

# 6. Axioms of every manuscript theorem and of every declaration.
lake env lean Audit.lean > checks/axioms.log 2>&1 || { cat checks/axioms.log >&2; exit 1; }
python3 scripts/check-axioms.py checks/axioms.log

# 7. The elaborated statement of every manuscript theorem and of every definition it reaches.
python3 scripts/statements.py
echo "verify: passed"
