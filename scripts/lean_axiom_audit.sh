#!/bin/sh
# Axiom audit of the Lake project in lean/.
#
# For each module given (paths such as lean/ShuffleLattice.lean or
# lean/Shuffle/Lattice.lean; default: the cited files lean/Shuffle*.lean and
# the shared modules lean/Shuffle/*.lean), prints
#   * the number of theorems the module itself defines and the union of the
#     axioms they depend on, and
#   * for a cited file, the same for all theorems it provides, i.e. its own
#     plus those of the project modules it imports (the material that used to
#     be copied into it).
# Fails if any theorem depends on an axiom other than propext,
# Classical.choice, Quot.sound (so in particular on sorryAx or
# Lean.ofReduceBool). With AUDIT_VERBOSE=1 every theorem is listed with its
# axioms.
set -e
cd "$(dirname "$0")/../lean"
export PATH="$HOME/.elan/bin:$PATH"
lake build -q >/dev/null 2>&1 || { echo "lake build failed"; lake build 2>&1 | tail -20; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ $# -eq 0 ]; then set -- Shuffle*.lean Shuffle/*.lean; else
  for a in "$@"; do shift; set -- "$@" "${a#lean/}"; done; fi
status=0
for f in "$@"; do
  m=$(echo "${f%.lean}" | tr / .)
  cat > "$tmp/audit.lean" <<LEAN
import Lean
import $m

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [\`\`propext, \`\`Classical.choice, \`\`Quot.sound]
  let verbose := (← IO.getEnv "AUDIT_VERBOSE") == some "1"
  let some me := env.getModuleIdx? \`$m | throwError "module not found"
  let mut nOwn : Nat := 0
  let mut nAll : Nat := 0
  let mut own : NameSet := {}
  let mut all : NameSet := {}
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if n.isInternal then continue
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx.toNat]!
      unless mod.getRoot.toString.startsWith "Shuffle" do continue
      let axs ← Lean.collectAxioms n
      nAll := nAll + 1
      for a in axs do all := all.insert a
      if idx == me then
        nOwn := nOwn + 1
        for a in axs do own := own.insert a
        if verbose then IO.println s!"  {n} : {axs.toList}"
      let extra := axs.filter (fun a => !std.contains a)
      if extra.size > 0 then bad := bad.push (n, extra)
  IO.println s!"AUDIT theorems={nOwn} axioms={own.toList} with-imports: theorems={nAll} axioms={all.toList} nonstandard={bad.toList}"
LEAN
  out=$(lake env lean "$tmp/audit.lean" 2>&1 | grep -E "AUDIT|error|^  " || true)
  echo "lean/$f: $out"
  case "$out" in
    *"nonstandard=[]"*) ;;
    *) status=1 ;;
  esac
done
exit $status
