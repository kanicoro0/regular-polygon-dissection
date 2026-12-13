#!/usr/bin/env bash
# Run at the project root. No fetch, clean, or dependency update.
# Options are additive. See REPRODUCING.md for the two independent builds.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
src=research/regular-polygons/three-piece
tools=$(cd "$src" && pwd)
targets=(PolygonDissection.Research.MeasureDissection PolygonDissection.Research.TriangleSquare)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
lean --version
lake build "${targets[@]}"
check_log() {
  if grep -E 'error:|PANIC|uncaught|sorryAx|declaration uses .sorry.' "$1"; then exit 1; fi
}
for name in Tests Audit; do
  file="${name,,}.txt"
  lake env lean -s 65536 "$src/$name.lean" > "$tmp/$file" 2>&1 ||
    { cat "$tmp/$file"; exit 1; }
  check_log "$tmp/$file"
  diff -u "$src/$file" "$tmp/$file"
  grep -E '^(modules |axiom union |PD term closure |.ThreePieceChecks)' "$tmp/$file"
done
compare_counts() {
  local label=$1
  diff -u "$tools/$label.tsv" "$tmp/$label/summary"
  (cd "$tmp/$label" && sha256sum -c --quiet "$tools/$label.sha256")
  python3 "$tools/counts.py" --nodes "$tmp/$label"/*.nodes
}
while (($#)); do
  case "$1" in
    --measure)
      bash "$src/measure.sh" "$tmp/current"
      compare_counts current ;;
    --replay|--modules)
      mode=()
      if [[ $1 == --modules ]]; then mode=(modules); fi
      mapfile -t roots < <(awk '$1=="#closure" && $2=="\"all\"" {for(i=3; i<=NF; i++) print $i}' "$src/all.lean.in")
      (("${#roots[@]}" > 0))
      lake env lean -s 65536 --run "$src/Replay.lean" "${mode[@]}" "${targets[@]}" + "${roots[@]}" \
        2>&1 | tee "$tmp/replay.log"
      check_log "$tmp/replay.log"
      grep -q "^Replayed ${#roots[@]} theorems," "$tmp/replay.log" ;;
    --public)
      label=${1#--}
      mode=()
      tags=(public)
      record=comparison.txt
      shift
      old=$(cd "${1:?pass the path of the built baseline}" && pwd)
      lake env lean -s 65536 --run "$src/Compare.lean" "$old/.lake/build/lib/lean" "${mode[@]}" \
        2>&1 | tee "$tmp/comparison.log"
      check_log "$tmp/comparison.log"
      diff -u "$src/$record" "$tmp/comparison.log"
      (cd "$old" && bash "$tools/measure.sh" "$tmp/$label" "${tags[@]}")
      compare_counts "$label" ;;
    *) echo "unknown option $1" >&2; exit 1 ;;
  esac
  shift
done
echo 'Three-piece checks passed.'
