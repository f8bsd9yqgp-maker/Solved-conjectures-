#!/usr/bin/env bash
set -euo pipefail
# Set MATHLIB_DIR to a full mathlib v4.19.0 checkout with dependencies built.
: "${MATHLIB_DIR:?Set MATHLIB_DIR to your mathlib v4.19.0 checkout}"
src="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$work"
cd "$MATHLIB_DIR"
lean --version
git rev-parse HEAD
compile() {
  local f="$1"
  lake env lean --root="$src" -o "$work/$f.olean" "$src/$f.lean" > "$work/$f.out" 2>&1 || { cat "$work/$f.out" >&2; return 1; }
}
compile AgingModel & a=$!
compile PoissonForward & b=$!
wait "$a"; wait "$b"
compile ReferenceMoments & a=$!
compile AgingClock & b=$!
compile CountClock & c=$!
wait "$a"; wait "$b"; wait "$c"
compile AgingSurvival
compile LatchFlux & a=$!
compile ReferenceODE & b=$!
compile StoppedCoupling & c=$!
wait "$a"; wait "$b"; wait "$c"
compile AgingHazard & a=$!
compile ReplayPath & b=$!
wait "$a"; wait "$b"
compile AgingEnvelope & a=$!
compile LocalCountGap & b=$!
compile SmoothReference & c=$!
compile BipartiteLumping & d=$!
compile ReferenceProjection & e=$!
wait "$a"; wait "$b"; wait "$c"; wait "$d"; wait "$e"
compile WalkLimit & a=$!
compile ReferenceMatch & b=$!
compile TimedHistory & c=$!
wait "$a"; wait "$b"; wait "$c"
compile BipartiteCounterexample & a=$!
compile TimedAging & b=$!
wait "$a"; wait "$b"
for f in AgingModel PoissonForward ReferenceMoments AgingClock AgingSurvival CountClock LatchFlux ReferenceODE AgingHazard AgingEnvelope WalkLimit StoppedCoupling ReplayPath LocalCountGap SmoothReference BipartiteLumping ReferenceProjection ReferenceMatch BipartiteCounterexample TimedHistory TimedAging; do
  cat "$work/$f.out"
done
