#!/usr/bin/env bash
# Run in formal/ after lake build, using Lean 4.36.0.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
python3 -B -u verify.py 2>&1 | tee logs/axioms-and-controls.txt
for name in Bridge Foreman Final Centered ModelStep Galvin Compact Singular Split Palette; do
  leanchecker -v --fresh "$name" 2>&1 | tee "logs/kernel-$name.txt"
  grep -Fxq "replaying $name with --fresh" "logs/kernel-$name.txt"
  echo "Fresh kernel replay completed for $name including imports."
done
