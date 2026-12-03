#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "$1"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -j1 -DwarningAsError=true --root="$src" "$src/ProductCorner.lean"
