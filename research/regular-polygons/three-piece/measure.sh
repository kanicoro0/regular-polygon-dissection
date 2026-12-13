#!/usr/bin/env bash
# Run in the measured checkout. Each blank-line separated block is a
# fresh environment importing exactly the modules that define its roots.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
export PD_STATS
PD_STATS=$(cd "$1" && pwd)
shift
if [[ $# == 0 ]]; then set -- regular common interior all; fi
files=()
for tag in "$@"; do
  template="$src/$tag.lean.in"
  # Let Lean share imports only within a block. An equation lemma can
  # have copies in several modules, so superfluous imports matter here.
  awk -v out="$PD_STATS/$tag" 'BEGIN {RS=""} {f=out NR ".in"; print $0 > f; close(f); print f}' \
    "$template" > "$PD_STATS/$tag.blocks"
  while read -r block; do
    probe="${block%.in}.lean"
    log="${block%.in}.log"
    { grep '^import ' "$block"; cat "$src/Closure.lean"; grep '^#closure ' "$block"; } > "$probe"
    lake env lean -s 65536 "$probe" > "$log" 2>&1 || { cat "$log"; exit 1; }
    if grep -E 'error:|PANIC|uncaught' "$log"; then exit 1; fi
    while IFS='"' read -r _ name _; do
      test -s "$PD_STATS/$name.types"
      files+=("$PD_STATS/$name.tsv")
    done < <(grep '^#closure ' "$block")
  done < "$PD_STATS/$tag.blocks"
done
python3 "$src/counts.py" "${files[@]}" | tee "$PD_STATS/summary"
