#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
mathlib="$1"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cd "$mathlib"
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
for mod in IsolationRules IsolationTables IsolationJoin IsolationWitness; do
  lean -j1 -DwarningAsError=true --root="$src" -o "$build/$mod.olean" "$src/$mod.lean"
done
