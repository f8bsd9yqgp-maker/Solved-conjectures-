#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
mathlib=${1:-${MATHLIB_DIR:-}}
[[ -d "$mathlib" ]] || { echo "Usage: $0 /path/to/mathlib" >&2; exit 2; }
cd -- "$mathlib"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
for module in Interface Structural Projection RankProfile Boundary Sufficiency Uniqueness Main Endpoint; do
  printf 'Checking %s.lean\n' "$module"
  lean -DwarningAsError=true --root="$src" -o "$build/$module.olean" "$src/$module.lean"
done
