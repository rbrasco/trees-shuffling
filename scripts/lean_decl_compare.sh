#!/bin/sh
# Machine-checked comparison of the Lean declarations before and after the
# Lake refactor of lean/ (shared material moved to lean/Shuffle/*.lean).
#
#   sh scripts/lean_decl_compare.sh [REV]
#
# REV (default 924baba, the last commit with the 38 standalone files) is
# checked out into a temporary directory and every lean/ShuffleX.lean of REV is
# compiled standalone with an appended dump command; then every module
# ShuffleX of the current Lake project is imported (`lake env lean`) with the
# same dump command. The dump lists, for every declaration (theorems, defs,
# inductives, constructors, ...), its name and a hash of its type (binder names
# and binder info included) and, for defs, of its value, with all constant
# names normalised by deleting the file namespaces `ShuffleX` (the only
# renaming the refactor did) and auxiliary matchers/proofs replaced by a hash of
# their type. For each file every declaration of REV must exist after the
# refactor (in the module or in a project module it imports) with the same
# type hash, and every def with the same value hash. Prints LOST /
# TYPE-CHANGED / VALUE-CHANGED lines and a SUMMARY; exits 1 on any difference.
set -e
cd "$(dirname "$0")/.."
root=$(pwd)
export PATH="$HOME/.elan/bin:$PATH"
rev=${1:-924baba}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/old" "$tmp/before" "$tmp/after"
git archive "$rev" lean | tar -x -C "$tmp/old"
nsset=$(ls "$tmp"/old/lean/Shuffle*.lean | xargs -n1 basename | sed 's/\.lean$//' | awk '{printf "%s\"%s\"", (NR>1?", ":""), $0}')
cat > "$tmp/dump.lean" <<'LEAN'

open Lean in
partial def dumpNormE_ (env : Environment) (f : Name → Name) (e : Expr) : Expr :=
  e.replace fun e => match e with
    | .const n us =>
      let isAux : Bool := Meta.isMatcherCore env n || (match n with
        | .str _ s => s.startsWith "_proof_" || s.startsWith "proof_" || s.startsWith "match_"
        | _ => false)
      if isAux then
        match env.find? n with
        | some ci => some (.const (Name.mkSimple s!"aux_{(dumpNormE_ env f ci.type).hash}") us)
        | none => some (.const (f n) us)
      else some (.const (f n) us)
    | .proj s i b => some (.proj (f s) i (dumpNormE_ env f b))
    | _ => none

open Lean in
partial def dumpHash_ (e : Expr) : UInt64 :=
  match e with
  | .forallE n t b bi => mixHash (mixHash (mixHash 11 (hash n.eraseMacroScopes)) (hash (toString (repr bi)))) (mixHash (dumpHash_ t) (dumpHash_ b))
  | .lam n t b bi => mixHash (mixHash (mixHash 13 (hash n.eraseMacroScopes)) (hash (toString (repr bi)))) (mixHash (dumpHash_ t) (dumpHash_ b))
  | .app f a => mixHash 17 (mixHash (dumpHash_ f) (dumpHash_ a))
  | .letE n t v b _ => mixHash (mixHash 19 (hash n.eraseMacroScopes)) (mixHash (dumpHash_ t) (mixHash (dumpHash_ v) (dumpHash_ b)))
  | .mdata _ b => dumpHash_ b
  | .proj s i b => mixHash (mixHash 23 (hash s)) (mixHash (hash i) (dumpHash_ b))
  | e => e.hash

open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let nsSet : List String := [NSSET]
  let normName : Name → Name := fun n => n.components.foldl (fun acc c => match c with
      | .str _ s => if nsSet.contains s then acc else .str acc s
      | .num _ k => .num acc k
      | .anonymous => acc) .anonymous
  let norm : Expr → Expr := dumpNormE_ env normName
  -- own constants, plus (after refactor) constants of imported project modules
  let mut cs : Array (Name × ConstantInfo) := env.constants.map₂.toArray
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if (m.getRoot.toString.startsWith "Shuffle") then cs := cs.push (n, ci)
  let mut lines : Array String := #[]
  for (n, ci) in cs do
    let mut aux := n.isInternal || isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n
    if let .str _ s := n then
      let numSuffix (p : String) : Bool := s.startsWith p && (s.drop p.length).all Char.isDigit && s.length > p.length
      if numSuffix "eq_" || s == "eq_def" || s == "eq_unfold" || numSuffix "match_" || numSuffix "proof_" then aux := true
    let rng ← match (← findDeclarationRanges? n) with
      | some r => pure s!"{r.range.pos.line}-{r.range.endPos.line}"
      | none => pure "?"
    let kind := match ci with
      | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind"
      | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
    if kind == "rec" then aux := true
    let ty := norm ci.type
    let vh : String := match ci with
      | .defnInfo d => toString (norm d.value).hash
      | _ => "-"
    let tyS ← if aux then pure "" else liftTermElabM do
      withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.deepTerms false) do
        return (← ppExpr ty).pretty 100000
    let depsE : Array Name := match ci with
      | .defnInfo d => (norm ci.type).getUsedConstants ++ (norm d.value).getUsedConstants
      | .inductInfo i => (norm ci.type).getUsedConstants ++ i.ctors.toArray.map normName
      | _ => (norm ci.type).getUsedConstants
    let deps := ",".intercalate (depsE.toList.eraseDups.map toString)
    let vdepsE : Array Name := match ci with
      | .thmInfo t => (norm t.value).getUsedConstants
      | _ => #[]
    let vdeps := ",".intercalate (vdepsE.toList.eraseDups.map toString)
    lines := lines.push s!"{kind}\t{normName n}\t{dumpHash_ ty}\t{vh}\t{n}\t{deps}\t{vdeps}\t{if aux then 1 else 0}\t{rng}\t{tyS.replace "\n" " "}"
  let out := "\n".intercalate (lines.qsort (· < ·)).toList
  IO.FS.writeFile (System.FilePath.mk (← IO.getEnv "DUMP_OUT").get!) (out ++ "\n")
LEAN
sed -i "s/\[NSSET\]/[$nsset]/" "$tmp/dump.lean"
( cd lean && lake build -q >/dev/null 2>&1 ) || { echo "lake build failed"; exit 1; }
# before: the standalone files of $rev
for f in "$tmp"/old/lean/Shuffle*.lean; do
  b=$(basename "$f" .lean)
  { printf 'import Lean\n'; grep -v '^import ' "$f" | sed 's/^#eval.*$//'; cat "$tmp/dump.lean"; } > "$tmp/old/$b.lean"
  echo "$tmp/old $b"
done | xargs -P "${JOBS:-4}" -n 2 sh -c 'cd "$0" && DUMP_OUT="$0/../before/$1.tsv" lean "$1.lean" >/dev/null 2>&1 || echo "before: $1 failed"'
# after: the modules of the Lake project
for f in "$tmp"/old/lean/Shuffle*.lean; do
  b=$(basename "$f" .lean)
  { printf 'import Lean\nimport %s\n' "$b"; cat "$tmp/dump.lean"; } > "$tmp/after_$b.lean"
  echo "$b"
done | xargs -P "${JOBS:-4}" -n 1 sh -c 'cd "'"$root"'/lean" && DUMP_OUT="'"$tmp"'/after/$0.tsv" lake env lean "'"$tmp"'/after_$0.lean" >/dev/null 2>&1 || echo "after: $0 failed"'
python3 - "$tmp/before" "$tmp/after" <<'PY'
import sys,glob,os,collections
B,A=sys.argv[1],sys.argv[2]
def load(p):
    d=collections.defaultdict(list)
    for line in open(p):
        k,nn,th,vh,n,deps,vdeps,aux,rng,ty=line.rstrip('\n').split('\t',9)
        if n.startswith('dumpNormE_') or n.startswith('dumpHash_'): continue
        d[nn].append(dict(k=k,th=th,vh=vh,n=n,aux=aux=='1',ty=ty))
    return d
tot=dict(files=0,decls=0,thms=0,lost=0,typechg=0,valchg=0,renamed=0)
for p in sorted(glob.glob(B+'/*.tsv')):
    f=os.path.basename(p)
    if not os.path.exists(A+'/'+f): print('MISSING after dump for',f); tot['lost']+=1; continue
    b=load(p); a=load(A+'/'+f); tot['files']+=1
    for nn,l in b.items():
        for x in l:
            if x['aux']: continue
            tot['decls']+=1; tot['thms']+= x['k']=='thm'
            ys=a.get(nn,[])
            ys=[y for y in ys if not y['aux']]
            if not ys: print(f'LOST {f[:-4]} {x["k"]} {x["n"]}'); tot['lost']+=1; continue
            same=[y for y in ys if y['k']==x['k'] and y['th']==x['th']]
            if not same: print(f'TYPE-CHANGED {f[:-4]} {x["n"]}\n   before: {x["ty"]}\n   after:  {ys[0]["ty"]}'); tot['typechg']+=1; continue
            if x['k'] in ('def','opaque') and not any(y['vh']==x['vh'] for y in same):
                print(f'VALUE-CHANGED {f[:-4]} {x["k"]} {x["n"]}'); tot['valchg']+=1
            if not any(y['n']==x['n'] for y in same): tot['renamed']+=1
print('SUMMARY',tot)
sys.exit(1 if tot['lost'] or tot['typechg'] or tot['valchg'] or tot['files']==0 else 0)
PY
