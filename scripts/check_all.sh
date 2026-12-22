#!/bin/sh
# Runs every computational and formal check of the extensions.
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
for s in shuffle_count shuffle_poset nfold_shuffles shuffle_families shuffle_rank shuffle_series shuffle_coarse shuffle_symmetry shuffle_chains shuffle_assoc shuffle_growth shuffle_sperner shuffle_assoc2 shuffle_symmetry2 shuffle_correlation shuffle_krank shuffle_sperner2 shuffle_correlation2 shuffle_correlation3 shuffle_klattice shuffle_symmetry3 shuffle_assoc3 shuffle_assoc4 shuffle_symmetry4 shuffle_symmetry5 shuffle_symmetry6 shuffle_stars shuffle_stars2 shuffle_stars3 shuffle_stars4 shuffle_stars5 shuffle_stars6 shuffle_stars7 shuffle_stars8 shuffle_stars9 shuffle_chains3 shuffle_ranklaw shuffle_qseries shuffle_unimodal shuffle_spiders shuffle_burnside3 shuffle_dendrex; do
  echo "######## scripts/$s.py"
  python3 "scripts/$s.py"
done
# Long exact runs (about 6 min together): shuffle_correlation4.py with --big (the default checks
# plus the 344 + 759 certificates of teo:pequenosC4 / obs:certC4) and the evidence of obs:evid3.
echo "######## scripts/shuffle_correlation4.py --big"
python3 scripts/shuffle_correlation4.py --big
echo "######## scripts/shuffle_correlation3_big.py"
out=$(python3 scripts/shuffle_correlation3_big.py)
echo "$out"
if echo "$out" | grep -q FAIL; then echo "shuffle_correlation3_big.py failed"; exit 1; fi
for pat in "(a) 276 pairs; 2484 triples; least ratio 2.914062" "connected posets: 238 outside T: 172" "(b) 344 pairs; 1720 triples"; do
  echo "$out" | grep -qF "$pat" || { echo "shuffle_correlation3_big.py: missing '$pat'"; exit 1; }
done
if command -v lake >/dev/null 2>&1; then
  # lean/ is a Lake project: the cited files lean/ShuffleX.lean import the
  # shared modules lean/Shuffle/*.lean. One build; the messages of each module
  # (#eval output, warnings) are then printed under its own heading.
  log=$(mktemp)
  if ! (cd lean && lake build) > "$log" 2>&1; then cat "$log"; rm -f "$log"; echo "lake build failed"; exit 1; fi
  for f in lean/Shuffle/*.lean lean/Shuffle*.lean; do
    m=$(echo "${f#lean/}" | sed 's/[.]lean$//' | tr / .)
    echo "######## $f"
    awk -v m="$m" '/^[^ ]+ [[][0-9]+[/][0-9]+[]] (Built|Replayed|Building|Compiling) / { cur = $4; next }
                   /^(Build completed|error: build failed)/ { cur = ""; next }
                   cur == m { print }' "$log"
  done
  if grep -q "sorry" "$log"; then grep "sorry" "$log"; rm -f "$log"; echo "WARNING: sorry in lean/"; exit 1; fi
  rm -f "$log"
  echo "######## axiom audit (only propext, Classical.choice, Quot.sound allowed)"
  sh scripts/lean_axiom_audit.sh || { echo "axiom audit failed"; exit 1; }
else
  echo "lake not found; skipping formal checks"
fi
echo "ALL CHECKS PASSED"
