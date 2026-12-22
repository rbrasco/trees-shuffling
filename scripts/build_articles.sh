#!/usr/bin/env bash
# Compila la nota para el tutor y los tres borradores de artículo de latex/articulos/ con
# tectonic. Falla si queda alguna referencia o cita sin definir, o alguna caja sobrellena de más de 10pt.
set -euo pipefail
cd "$(dirname "$0")/../latex/articulos"
fail=0
for d in nota_tutor dendrices correlacion sperner; do
  if ! tectonic -X compile --keep-logs "$d.tex" >"$d.tectonic.txt" 2>&1; then
    echo "tectonic failed on $d.tex:"; tail -n 30 "$d.tectonic.txt"; fail=1
  elif grep -Eq 'Warning: (Reference|Citation).*undefined|Overfull \\hbox \(([1-9][0-9]|[0-9]{3,})' "$d.log"; then
    echo "$d: undefined reference/citation or overfull box > 10pt:"; grep -E 'undefined|Overfull' "$d.log" | head; fail=1
  else
    echo "$d.pdf ok"
  fi
  rm -f "$d.tectonic.txt" "$d.log" "$d.aux" "$d.out"
done
exit $fail
