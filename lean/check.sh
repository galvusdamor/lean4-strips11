#!/usr/bin/env bash
# Elaborate the whole Strips11 development with the prebuilt Mathlib on LEAN_PATH,
# in dependency order, then print the axioms of the headline theorems.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH}"
for f in Basic TG Cost Residual Acyclic Dichotomy Bellman Hamming Refute Phi Sens \
         Bounds HoleBound Peel Reloc RelocSum RelocNP Cert Negative \
         LastStep FlipRank TotalGoal Normalize RelocPot Hole8 DetEffect Main; do
  echo "=== Strips11/$f.lean"
  lean -o "Strips11/$f.olean" "Strips11/$f.lean"
done
echo "=== union test (every module in one file)"
lean uniontest.lean
echo "all files elaborated, union imported"
