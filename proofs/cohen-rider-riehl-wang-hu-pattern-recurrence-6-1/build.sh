#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mathlib="${1:?Usage: build.sh /path/to/mathlib}"
out="$src/build"
mkdir -p "$out"
cd "$mathlib"
lake env bash --noprofile --norc -euo pipefail -c '
src="$1"; out="$2"; export LEAN_PATH="$out:$LEAN_PATH"
for m in CanonicalRails EndpointInvariance WordReconstruction TileRestriction RemoveBlocks NormalizationGeometry CanonicalInflation MaximalFirstReduction ReverseReduction BoundedDOW SymbolicBoundaries WeakAllocations ShapeWeights RawSemantics PatternRecurrence EndToEnd LabelSemantics; do
  echo "Checking $m"
  lean --root="$src" -o "$out/$m.olean" -DwarningAsError=true "$src/$m.lean"
done
' _ "$src" "$out"

