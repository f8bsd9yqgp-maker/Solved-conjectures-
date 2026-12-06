#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$(realpath "${LEAN_RESEARCH_ROOT:-../../.research-toolchain}")"
ml="$root/mathlib-v4.19.0"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export PATH="$root/lean-4.19.0-linux/bin:$PATH"
export LEAN_PATH="$build:$ml/.lake/build/lib/lean:$(find "$ml/.lake/packages" -path '*/.lake/build/lib/lean' | tr '\n' ':')"
lean --version
git -C "$ml" describe --exact-match --tags
lean -DwarningAsError=true -o "$build/CrimCertificate.olean" CrimCertificate.lean
lean -DwarningAsError=true CrimNine.lean

