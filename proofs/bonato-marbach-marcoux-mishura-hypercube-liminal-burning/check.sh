#!/usr/bin/env bash
set -euo pipefail
src="$(realpath "${1:-.}")"
export LEAN_PATH="$src:$(lake env printenv LEAN_PATH)"
for module in Rainbow BurningBridge BurningFamily BurningCertificate BurningUpper BurningUpperCore BurningUpperResult BurningGame BurningSymmetry BurningLower BurningOpening BurningPolicy BurningEndToEnd BurningCausal BurningPropagation HypercubeConjecture; do
  lean -j1 -DwarningAsError=true --root="$src" -o "$src/$module.olean" "$src/$module.lean"
done
