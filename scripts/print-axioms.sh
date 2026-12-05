#!/usr/bin/env bash
# Regenerate AXIOMS.txt from `#print axioms` in AxiomsReport.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
if [ -f "$HOME/.elan/env" ]; then
  # shellcheck disable=SC1091
  source "$HOME/.elan/env"
fi
lake env lean BurtonTranslationGap/AxiomsReport.lean > AXIOMS.txt 2>&1
echo "wrote AXIOMS.txt"
