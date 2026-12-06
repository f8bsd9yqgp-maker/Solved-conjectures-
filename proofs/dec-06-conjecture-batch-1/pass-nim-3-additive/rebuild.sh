#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean -DwarningAsError=true -o "$d/PassNim.olean" PassNim.lean
lean -DwarningAsError=true Additive145.lean
