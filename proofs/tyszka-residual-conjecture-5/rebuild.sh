#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
cd "$src"
lean --version
lean -o "$build/TyszkaDet.olean" TyszkaDet.lean
lean -o "$build/TyszkaCell.olean" TyszkaCell.lean
lean TyszkaBridge.lean
