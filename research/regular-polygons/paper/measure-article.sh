#!/usr/bin/env bash
# From the proof checkout, write the article's PD dependencies in a new directory.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo 'Usage: bash measure-article.sh new-output-directory' >&2
  exit 2
fi
paper=$(cd "$(dirname "$0")" && pwd)
closure=research/regular-polygons/three-piece/Closure.lean
test -s "$closure"
mkdir -- "$1"
out=$(realpath "$1")
lake env lean --root="$paper" -s 65536 -o "$out/Statements.olean" "$paper/Statements.lean" > "$out/statements.txt"
diff -u "$paper/statements.txt" "$out/statements.txt"
{
  echo 'import Statements'
  cat "$closure"
  printf '#closure "article"'
  awk -F"'" '/depends on axioms/ {printf " %s", $2} END {print ""}' "$out/statements.txt"
} > "$out/Measure.lean"
# Closure.lean restricts declarations by their defining module's project prefix.
# Its import list includes the Statements module in addition to the PD imports.
PD_STATS="$out" LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}" lake env lean -s 65536 "$out/Measure.lean"
# Emit direct references without changing the library or the statements.
PD_STATS="$out" LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}" lake env lean -s 65536 "$paper/DirectReferences.lean"
LC_ALL=C sort -o "$out/article.refs" "$out/article.refs"
(cd "$out" && sha256sum -c - <<'END'
f6e1dd84ff959ec5c8b4611aa912fa578a6307899538d492530bd5a0b22bdcb0  article.tsv
6091c00329d2d532d2e5f22a203d3f9aedfa993fcd3f7512e6ecd5259d53fde0  article.imports
a992671a9003b2c9eec46184c6518329bcc9b06396cde1fc0fc0ed13f1390b0c  article.types
a875fe13f967f977377a16cbf3fec4f4d6b920b5c96a597795f5f7c2aa3f6ed3  article.refs
END
)
