#!/usr/bin/env bash
set -euo pipefail
S="$(cd "$(dirname "$0")" && pwd)"
MATHLIB_DIR="${MATHLIB_DIR:-$PWD}"
cd "$MATHLIB_DIR"
lean --version
git rev-parse HEAD
lake env lean -DwarningAsError=true "$S/KawabeZeroCyclic.lean"
