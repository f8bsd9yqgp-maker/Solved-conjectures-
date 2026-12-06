#!/usr/bin/env bash
set -euo pipefail
root="$(realpath "${LEAN_RESEARCH_ROOT:-$(dirname "$0")/../../.research-toolchain}")"
ml="$root/mathlib-v4.19.0"
export PATH="$root/lean-4.19.0-linux/bin:$PATH" LEAN_PATH="$ml/.lake/build/lib/lean:$(find "$ml/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd: -)"
lean --version
git -C "$ml" describe --exact-match --tags
cd "$(dirname "$0")"
lean "${1:-CrimCertificate.lean}"
