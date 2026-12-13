# Independent type checking of the exported proofs

The following commands check the proofs in this distribution using external tools. PD denotes the project root.

## Tools

Use Lean 4.19.0. In a temporary directory outside PD the following
commands build the tools at the revisions used for the manuscript.
The Rust build here used Rust and Cargo 1.89.0 on Linux x86-64.
Use local copies of the pinned sources if available.

```bash
set -euo pipefail
tools=$(mktemp -d)
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover/lean4export.git "$tools/export"
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover/lean4checker.git "$tools/replay"
git clone https://github.com/ammkrn/nanoda_lib.git "$tools/nanoda"
(cd "$tools/export"
 test "$(git rev-parse HEAD)" = bae5a4a9c1cddec1fd97a82907cb5be9da884b2d
 lake build lean4export)
(cd "$tools/replay"
 test "$(git rev-parse HEAD)" = e11f65c651edd58d68ba260015d2bfde5102cd7f
 lake build lean4checker)
(cd "$tools/nanoda"
 git checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
 cargo build --locked --release --bin nanoda_bin)
exporter=$tools/export/.lake/build/bin/lean4export
checker=$tools/nanoda/target/release/nanoda_bin
replay=$tools/replay/.lake/build/bin/lean4checker
```

## Root selection and input

Start at the root of the manuscript checkout. Use the two library entry
points below, with the existing dependencies specified by
`lake-manifest.json`. The [input list](../three-piece/all.lean.in) contains two
commands. Only the first, named `all`, specifies the 34 roots.

```bash
paper=${paper:-$PWD/research/regular-polygons/paper}
test -f "$paper/Statements.lean"
checkdir=$(mktemp -d)
lake build PolygonDissection.Research.MeasureDissection PolygonDissection.Research.TriangleSquare
lake env lean -s 65536 "$paper/Statements.lean" > "$checkdir/statements.txt"
diff -u "$paper/statements.txt" "$checkdir/statements.txt"
bash "$paper/verify-export.sh" "$exporter" "$checker" "$checkdir/receipt"
python3 "$paper/negative-controls.py" "$checker" "$checkdir/receipt"
bash "$paper/verify-export.sh" --paper "$exporter" "$checker" "$checkdir/article"
sed '$d' "$checkdir/article/nanoda_pp.txt" | diff -u "$paper/article-types.txt" -
```

[`Statements.lean`](Statements.lean) is a client of the library. Its four
statements spell out the three main theorems of the text, separating the two
parts of the component theorem. In particular `many` uses the original
family and motions at equality. It also proves the rounded square bound
including the extra unit forced by the boundary count. The client prints
the axiom report for the minimum over almost-everywhere representatives. The additional
statements are checked by Lean and by nanoda in a second export. This is
useful because the wrapper `regular_tiling_contacts` and the minimum theorem
do not belong to the original 34-root term closure. The former calls
`Diagram.exterior_contacts`, which does.

[`verify-export.sh`](verify-export.sh) takes a new output directory.
It writes the list of roots, a newline-delimited export, the checker
configuration and log, formatted statements and checksums. Provide about
two GiB of space including both exports and the temporary copy for the controls.
The pretty-printer in nanoda 0.4.33 opens a pre-existing output file,
so the script creates one first. The last two hash comparisons distinguish
acceptance by the kernel from exact reproduction of the archived bytes.

[`negative-controls.py`](negative-controls.py) runs only on the identified
export. It removes one allowed axiom, then in a temporary copy replaces
the value of `TriangleSquare.Simple.normalized` by the value of
`RowGraph.Regular.bound` without altering the target type. It checks
for the two specific failure diagnostics. It leaves the good export,
sources and build directories intact.

## Observations on 13 December 2026

The new project build used an initially empty `.lake/build` and the
pinned dependency cache. The extracted list of roots, export and pretty
print agreed with the audit. The only axiom declarations in the export
were `propext`, `Classical.choice` and `Quot.sound`. An unlisted axiom
causes a hard error. The positive test reported

```text
Checked 46219 declarations with no errors
```

The two tests on modified inputs reported

```text
Rejected as expected: unpermitted axiom "Classical.choice"
Rejected as expected: self.def_eq(u, v)
```

| File | SHA-256 |
| --- | --- |
| `roots34.txt` | `4af7a1476d5aa12f123c96b12cbaae9922ee8f3331510c6628a60d09e92b066e` |
| `export34.ndjson` (343,301,792 bytes) | `f1cfdee51d2e5baeb2a5114c37a46f4a32a7c00d24ec31e00fcd42b74e881554` |
| `nanoda_pp.txt` | `d7c42cef6ca2ac28a95514b6bad1e2e289e43158aeedf9170ea399e7104d3e93` |

In the second mode, `--paper`, the script compiles the article's Lean client
into the output directory, checks its axiom report and exports just the
four declarations in that file and the minimum theorem. The result was

```text
Checked 46147 declarations with no errors
```

The [pretty-printed types](article-types.txt) end with the same three axioms.
The copy in Git omits the trailing blank line. The hash below uses the raw output.

| File | SHA-256 |
| --- | --- |
| `roots5.txt` | `2c46b85fd035cc1b8e7f813e62c1e2d0daf23589b57db6ca71e8f69a62708d39` |
| `export5.ndjson` (342,573,942 bytes) | `aa7f0b552d0a1c3c8b248ecd2327e68749128a6d6c14314b92ace3ba5bf75a31` |
| `nanoda_pp.txt` in the article output | `8d48daef6526aa905ed7ad96de80f693e2872a66e3452ef7e5446e22465ea667` |

The two totals include imported mathematics and Lean dependencies. They
overlap and must not be added. The first export covers 3,951 project
declarations under the term-closure convention of the paper.
Nanoda uses its own Rust implementation of
type checking. It checks the exported terms. One still has to trust
the identification of the exported constants, inspect the theorem
statements and check their interpretation as mathematics.

## Module replay with Lean

This check uses the Lean kernel. Build just the two named targets in a fresh checkout to reproduce the recorded 377-module replay. After a default distribution build the prefix also selects the import-only root. The commands below remove that single name from the comparison list. Run from the project root after preparing the tools above.

```bash
test "$(find .lake/build/lib/lean/PolygonDissection -name '*.olean' | wc -l)" = 377
LEAN_NUM_THREADS=2 lake env "$replay" -v PolygonDissection > "$checkdir/lean4checker.log" 2>&1
awk '$1=="replaying" && $2!="PolygonDissection" {print $2}' "$checkdir/lean4checker.log" | LC_ALL=C sort > "$checkdir/replayed.modules"
test "$(wc -l < "$checkdir/replayed.modules")" = 377
```

Each module is replayed against its imports. The `--fresh` flag of
lean4checker has a different single-module meaning and is omitted here.
The import list can be compared byte-for-byte with `all.imports` from
the dependency measurement. The [existing verifier](../three-piece/verify.sh)
also implements its own Lean replay of the dependencies of the 34
selected statements.
