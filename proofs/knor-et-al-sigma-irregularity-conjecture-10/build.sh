#!/usr/bin/env bash
set -euo pipefail
# Run in a Lean 4.19.0 + mathlib 4.19.0 project; args are the two source paths.
graph="$(realpath "${1:-SigmaGraph.lean}")"
optimizer="$(realpath "${2:-Sigma.lean}")"
assembly="$(realpath "${3:-SigmaAssembly.lean}")"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
env_lib="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
export LEAN_PATH="$out:${env_lib:-}"
"$lean_bin" -j 1 -DwarningAsError=true --root="$(dirname "$graph")" -o "$out/SigmaGraph.olean" "$graph"
"$lean_bin" -j 1 -DwarningAsError=true --root="$(dirname "$optimizer")" -o "$out/Sigma.olean" "$optimizer"
"$lean_bin" -j 1 -DwarningAsError=true --root="$(dirname "$assembly")" "$assembly"
