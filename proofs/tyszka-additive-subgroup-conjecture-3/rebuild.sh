#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for m in TyszkaDet TyszkaCell TyszkaBridge TyszkaInt TyszkaIntAssembly TyszkaGroup TyszkaConj3; do
  lean -o "$d/$m.olean" "$m.lean"
done
lean TyszkaFinal.lean
