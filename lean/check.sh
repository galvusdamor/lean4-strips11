#!/usr/bin/env bash
# Elaborate the Strips11 development with the prebuilt Mathlib on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH}"
for f in Basic TG Cost Acyclic Residual Dichotomy Hamming Phi Sens Refute Bellman Main; do
  echo "=== Strips11/$f.lean"
  lean -o "Strips11/$f.olean" "Strips11/$f.lean"
done
echo "all files elaborated"
