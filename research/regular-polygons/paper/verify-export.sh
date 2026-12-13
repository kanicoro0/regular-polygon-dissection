#!/usr/bin/env bash
# Run in a built PD checkout. The output directory must be new.
set -euo pipefail
count=34
if [[ ${1:-} == --paper ]]; then count=5; shift; fi
if [[ $# != 3 || ! -x $1 || ! -x $2 ]]; then
  echo 'Usage: bash verify-export.sh [--paper] /path/to/lean4export /path/to/nanoda_bin new-directory' >&2
  exit 2
fi
exporter=$(realpath "$1")
checker=$(realpath "$2")
inputs=research/regular-polygons/three-piece/all.lean.in
test -f "$inputs"
mkdir -- "$3"
out=$(realpath "$3")
if [[ $count == 34 ]]; then
  awk '$1=="#closure" && $2=="\"all\"" {for(i=3; i<=NF; i++) print $i}' "$inputs" > "$out/roots34.txt"
  (cd "$out" && echo '4af7a1476d5aa12f123c96b12cbaae9922ee8f3331510c6628a60d09e92b066e  roots34.txt' | sha256sum -c -)
  modules=(PolygonDissection.Research.MeasureDissection PolygonDissection.Research.TriangleSquare)
else
  paper=$(cd "$(dirname "$0")" && pwd)
  lake env lean --root="$paper" -s 65536 -o "$out/Statements.olean" "$paper/Statements.lean" > "$out/statements.txt"
  diff -u "$paper/statements.txt" "$out/statements.txt"
  awk -F"'" '/depends on axioms/ {print $2}' "$out/statements.txt" > "$out/roots5.txt"
  modules=(Statements)
fi
mapfile -t roots < "$out/roots$count.txt"
((${#roots[@]} == count))
# Only the paper mode loads an additional module, in the new directory.
LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}" lake env "$exporter" "${modules[@]}" -- "${roots[@]}" > "$out/export$count.ndjson"
cd "$out"
python3 - "$count" <<'PY'
import json
import sys
from pathlib import Path
n = sys.argv[1]
def path(name):
    return str(Path(name).resolve())
config = dict(
    export_file_path=path(f"export{n}.ndjson"), use_stdin=False,
    num_threads=3, stack_size_bytes=1073741824,
    permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
    unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
    pp_declars=Path(f"roots{n}.txt").read_text().splitlines(),
    pp_options=dict(all=False, explicit=False, universes=False, notation=True,
                    proofs=False, indent=2, width=120),
    pp_to_stdout=False, pp_output_path=path("nanoda_pp.txt"),
    print_success_message=True, declar_sep="\n\n")
Path(f"nanoda{n}.json").write_text(json.dumps(config, indent=1) + "\n")
PY
# The checker opens an existing pretty-print destination for writing.
: > nanoda_pp.txt
"$checker" "nanoda$count.json" 2>&1 | tee "nanoda$count.log"
sha256sum "export$count.ndjson" nanoda_pp.txt | tee SHA256SUMS
if [[ $count == 5 ]]; then
  grep -Fxq 'Checked 46147 declarations with no errors' nanoda5.log
  sha256sum -c - <<'END'
2c46b85fd035cc1b8e7f813e62c1e2d0daf23589b57db6ca71e8f69a62708d39  roots5.txt
aa7f0b552d0a1c3c8b248ecd2327e68749128a6d6c14314b92ace3ba5bf75a31  export5.ndjson
8d48daef6526aa905ed7ad96de80f693e2872a66e3452ef7e5446e22465ea667  nanoda_pp.txt
END
  exit 0
fi
grep -Fxq 'Checked 46219 declarations with no errors' nanoda34.log
# Separate the semantic result from byte identity with the reference export.
sha256sum -c - <<'END'
f1cfdee51d2e5baeb2a5114c37a46f4a32a7c00d24ec31e00fcd42b74e881554  export34.ndjson
d7c42cef6ca2ac28a95514b6bad1e2e289e43158aeedf9170ea399e7104d3e93  nanoda_pp.txt
END
