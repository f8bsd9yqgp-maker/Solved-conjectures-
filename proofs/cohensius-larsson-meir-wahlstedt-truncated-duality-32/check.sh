#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cd "${1:?Usage: check.sh /path/to/mathlib}"
lake env bash -c '
set -euo pipefail
export LEAN_PATH="$2:$LEAN_PATH"
for module in TruncatedJump TruncatedBlocks TruncatedFormula TruncatedConvergence TruncatedArithmetic TruncatedGame; do
  lean --root="$1" -DwarningAsError=true -o "$2/$module.olean" "$1/$module.lean"
done
' _ "$here" "$out"
