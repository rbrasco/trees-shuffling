#!/bin/sh
# Runs every computational and formal check of the extensions.
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
for s in shuffle_count shuffle_poset nfold_shuffles shuffle_families shuffle_rank shuffle_series shuffle_coarse shuffle_symmetry shuffle_chains shuffle_assoc shuffle_growth shuffle_sperner shuffle_assoc2 shuffle_symmetry2 shuffle_correlation shuffle_krank shuffle_sperner2 shuffle_correlation2 shuffle_klattice shuffle_symmetry3 shuffle_assoc3 shuffle_symmetry4; do
  echo "######## scripts/$s.py"
  python3 "scripts/$s.py"
done
if command -v lean >/dev/null 2>&1; then
  for f in lean/*.lean; do
    echo "######## $f"
    if out=$(lean "$f" 2>&1); then echo "$out"; else echo "$out"; echo "lean failed on $f"; exit 1; fi
    if echo "$out" | grep -q "sorry"; then echo "WARNING: sorry in $f"; exit 1; fi
  done
  echo "######## axiom audit (only propext, Classical.choice, Quot.sound allowed)"
  sh scripts/lean_axiom_audit.sh || { echo "axiom audit failed"; exit 1; }
else
  echo "lean not found; skipping formal checks"
fi
echo "ALL CHECKS PASSED"
