#!/bin/sh
# keelc's module map, computed from the source so it can't go stale: for each module of
# ref/src/Keel, in pipeline order, its entry point as path:line, the first line of its header
# comment, what it imports and what imports it. keel-explore.scm shows it in Helix; run it from
# anywhere in the repository.
set -eu
cd "$(git rev-parse --show-toplevel)"
dir=ref/src/Keel
# Pipeline order, each module with the function (or data type) to start reading at.
modules="Parser:parseModule Modules:loadModulesWith Prelude:withPrelude Infer:inferProgram
Termination:terminatingGroups Syntax:Term Elab:elaborate Check:checkProgram Mono:typecheck
Opt:optimizeWith Eval:eval Lower:lower Range:ranges Fold:fold Asm:Asm Runtime:alloc
AArch64:prepareAt X86:compileX86 RiscV:compileRiscVFor Toolchain:buildNative Lsp:serve"
# A module the list doesn't know yet goes last, entered at its first exported function.
for f in "$dir"/*.hs; do
  m=$(basename "$f" .hs)
  case " $(echo $modules) " in *" $m:"*) ;; *) modules="$modules $m:" ;; esac
done

at() { grep -nE "^($1 ::|data $1( |$))" "$2" | head -1 | cut -d: -f1; }

echo "keelc's modules, in pipeline order. Enter jumps to a module's entry point; spec/tour.md explains them."
echo
echo "keelc        ref/app/keelc.hs:$(at main ref/app/keelc.hs)  main  (the driver)"
for me in $modules; do
  m=${me%%:*} entry=${me#*:} f=$dir/${me%%:*}.hs
  [ -f "$f" ] || continue
  line=
  [ -z "$entry" ] || line=$(at "$entry" "$f")
  if [ -z "$line" ]; then
    exports=$(awk '/^module /,/where/' "$f" | tr -d '\n' | sed -E 's/^module [A-Za-z.]+ *\(?//; s/\) *where.*//; s/\([^)]*\)//g' | tr ',' ' ')
    entry=module
    for e in $exports; do
      case $e in [[:lower:]]*) line=$(at "$e" "$f") ;; *) continue ;; esac
      if [ -n "$line" ]; then entry=$e; break; fi
    done
    [ -n "$line" ] || line=$(grep -n '^module ' "$f" | head -1 | cut -d: -f1)
  fi
  printf '\n%-12s %s:%s  %s  (%s lines)\n' "$m" "$f" "$line" "$entry" "$(wc -l < "$f" | tr -d ' ')"
  grep -m1 -- '^-- |' "$f" | sed 's/^-- | */  /'
  printf '  imports  %s\n' "$(grep -oE '^import Keel\.[A-Za-z0-9]+' "$f" | sed 's/import Keel\.//' | sort -u | tr '\n' ' ')"
  printf '  used by  %s\n' "$(grep -lE "^import Keel\.$m( |$)" "$dir"/*.hs ref/app/*.hs | xargs -n1 basename | sed 's/\.hs$//' | tr '\n' ' ')"
done
