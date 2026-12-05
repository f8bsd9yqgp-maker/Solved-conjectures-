#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_RESEARCH_ROOT:?set to directory containing Lean 4.19.0 and a built mathlib-v4.19.0}"
src="$(cd "$(dirname "$0")" && pwd)"
bld="$(mktemp -d)"
trap 'rm -rf "$bld"' EXIT
cp "$src"/*.lean "$bld/"
export PATH="$LEAN_RESEARCH_ROOT/lean-4.19.0-linux/bin:$PATH"
ml="$LEAN_RESEARCH_ROOT/mathlib-v4.19.0"
export LEAN_PATH="$bld:$ml/.lake/build/lib/lean:$(find "$ml/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd: -)"
cd "$bld"
lean --version
printf 'mathlib: '; git -C "$ml" describe --exact-match --tags
lean -o SparseDepth.olean SparseDepth.lean
lean -o AnchorCoverage.olean AnchorCoverage.lean
lean -o Unrounded50.olean Unrounded50.lean
lean -o Search50.olean -c Search50.c Search50.lean
leanc -O3 -march=native -mpopcnt -shared -fPIC -fvisibility=default Search50.c -o Search50.so
# These four processes may take many CPU minutes. Each builds a Lean theorem,
# not just a text log. The generated C is ordinary Lean compiler output.
pids=()
for g in 0 1 2 3; do
  (time lean --plugin="$PWD/Search50.so" -o "Run$g.olean" "Run$g.lean") >"run$g.log" 2>&1 &
  pids+=("$!")
done
lean -o Masks50.olean Masks50.lean
lean -o SearchProof.olean SearchProof.lean
lean -o FinalLogic.olean FinalLogic.lean
lean -o PopTest.olean PopTest.lean
lean -o CountCertified.olean CountCertified.lean
for j in "${!pids[@]}"; do
  wait "${pids[$j]}"
  cat "run$j.log"
done
lean EndToEnd.lean
