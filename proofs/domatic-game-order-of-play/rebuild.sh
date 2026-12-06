#!/bin/bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
root="${LEAN_RESEARCH_ROOT:-$(realpath "$src/../../../.research-toolchain")}"
ml="$root/mathlib-v4.19.0"
export PATH="$root/lean-4.19.0-linux/bin:$PATH"
export LEAN_PATH="$ml/.lake/build/lib/lean:$(find "$ml/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd: -)"
lean --version
git -C "$ml" describe --exact-match --tags
lean -DwarningAsError=true "$src/DomaticGame.lean"
