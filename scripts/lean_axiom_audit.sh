#!/bin/sh
# Prints, for each Lean file given (default: lean/*.lean), the number of
# theorems it proves and the union of the axioms they depend on. Fails if any
# theorem depends on an axiom other than propext, Classical.choice, Quot.sound
# (so in particular on sorryAx or Lean.ofReduceBool).
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
[ $# -gt 0 ] || set -- lean/*.lean
status=0
for f in "$@"; do
  b=$(basename "$f")
  { echo "import Lean"; grep -v '^import ' "$f" | sed '/^#eval/d'; cat <<'LEAN'

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nThm : Nat := 0
  let mut all : NameSet := {}
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.map₂.toList do
    if let .thmInfo _ := ci then
      if n.isInternal then continue
      nThm := nThm + 1
      let axs ← Lean.collectAxioms n
      for a in axs do all := all.insert a
      let extra := axs.filter (fun a => !std.contains a)
      if extra.size > 0 then bad := bad.push (n, extra)
  logInfo m!"AUDIT theorems={nThm} axioms={all.toList} nonstandard={bad.toList}"
LEAN
  } > "$tmp/$b"
  out=$(cd "$tmp" && LEAN_PATH="${LEAN_PATH:-}" lean "$b" 2>&1 | grep -E "AUDIT|error" || true)
  echo "$f: $out"
  case "$out" in
    *"nonstandard=[]"*) ;;
    *) status=1 ;;
  esac
done
exit $status
