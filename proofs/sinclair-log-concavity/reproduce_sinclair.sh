#!/usr/bin/env bash
set -euo pipefail
project="${1:?usage: bash reproduce_sinclair.sh /path/to/mathlib-v4.19.0}"
src="$(cd "$(dirname "$0")" && pwd)"
cd "$project"
if [[ "$(lake env lean --version)" != *"version 4.19.0"* ]]; then
  echo 'Expected Lean 4.19.0' >&2
  exit 1
fi
lake env lean --version
if git rev-parse HEAD >/dev/null 2>&1; then
  printf 'mathlib revision: '
  git rev-parse HEAD
fi
B="$(mktemp -d)"
trap 'rm -rf "$B"' EXIT
lake env python3 "$src/build_sinclair.py" "$B"
