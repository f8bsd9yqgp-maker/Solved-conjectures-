#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
r="${LEAN_RESEARCH_ROOT:-$(cd "$src/../../.." && pwd)/.research-toolchain}"
ml="$r/mathlib-v4.19.0"
export PATH="$r/lean-4.19.0-linux/bin:$PATH"
export LEAN_PATH="$ml/.lake/build/lib/lean:$(find "$ml/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd: -)"
lean --version
git -C "$ml" describe --exact-match --tags
if grep -q '^import Mathlib.Combinatorics.SimpleGraph.AdjMatrix' "$src/Clow.lean" && [ ! -f "$ml/.lake/build/lib/lean/Mathlib/Combinatorics/SimpleGraph/AdjMatrix.olean" ]; then
  (cd "$ml"; lake build Mathlib.Combinatorics.SimpleGraph.AdjMatrix)
fi
lean -j 1 -DwarningAsError=true "$src/Clow.lean"
