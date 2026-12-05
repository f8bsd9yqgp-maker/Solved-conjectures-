#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_RESEARCH_ROOT:?set to the directory containing lean-4.19.0-linux and built mathlib-v4.19.0}"
src="$(cd "$(dirname "$0")" && pwd)"
ml="$LEAN_RESEARCH_ROOT/mathlib-v4.19.0"
export PATH="$LEAN_RESEARCH_ROOT/lean-4.19.0-linux/bin:$PATH"
export LEAN_PATH="$ml/.lake/build/lib/lean:$(find "$ml/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd: -)"
lean --version
printf 'mathlib: '; git -C "$ml" describe --exact-match --tags
lean "$src/Csikvari74.lean"
