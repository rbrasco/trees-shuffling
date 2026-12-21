#!/usr/bin/env bash
# Compila los doce documentos de latex/extensiones/ (documento general + partes I-V, en español y en
# inglés) con tectonic. Las referencias entre documentos usan xr-hyper, que lee los .aux de los demás:
# por eso se hacen dos pasadas sobre todos los documentos conservando los intermedios, y solo al final
# se borran. Falla si queda alguna referencia o cita sin definir, o alguna caja sobrellena de más de
# 10pt.
#
# Uso: scripts/build_papers.sh [--keep]   (--keep: no borrar .aux/.log/.out/.toc al terminar)
set -euo pipefail

cd "$(dirname "$0")/../latex/extensiones"

DOCS=(
  extensiones_0_resumen extensiones_I_reticulo extensiones_II_rangos
  extensiones_III_cadenas extensiones_IV_sperner extensiones_V_asociatividad
  extensions_0_overview_en extensions_I_lattice_en extensions_II_ranks_en
  extensions_III_chains_en extensions_IV_sperner_en extensions_V_associativity_en
)
KEEP=0
[[ "${1:-}" == "--keep" ]] && KEEP=1

cleanup() {
  if [[ $KEEP -eq 0 ]]; then
    for d in "${DOCS[@]}"; do rm -f "$d".aux "$d".log "$d".out "$d".toc; done
  fi
}
trap cleanup EXIT

for pass in 1 2; do
  echo "== pass $pass"
  for d in "${DOCS[@]}"; do
    if ! tectonic -X compile --keep-intermediates --keep-logs "$d.tex" >"$d.tectonic.txt" 2>&1; then
      echo "tectonic failed on $d.tex:"; tail -n 30 "$d.tectonic.txt"; rm -f "$d.tectonic.txt"; exit 1
    fi
    rm -f "$d.tectonic.txt"
  done
done

fail=0
for d in "${DOCS[@]}"; do
  log="$d.log"
  undef=$(grep -E "Reference .* undefined|Citation .* undefined|There were undefined" "$log" || true)
  over=$(grep -oE "Overfull \\\\hbox \(([0-9.]+)pt too wide\)" "$log" \
         | awk -F'[(p]' '{ if ($2+0 > 10) print }' || true)
  pages=$(pdfinfo "$d.pdf" 2>/dev/null | awk '/^Pages:/ {print $2}')
  printf '%-32s %4s pages\n' "$d" "${pages:-?}"
  if [[ -n "$undef" ]]; then echo "  undefined:"; echo "$undef" | sort -u | sed 's/^/    /'; fail=1; fi
  if [[ -n "$over" ]]; then echo "  overfull > 10pt:"; echo "$over" | sed 's/^/    /'; fail=1; fi
done
exit $fail
