# Reproducing version 1.1.0

Use one Bash session on Linux at the repository root. Both PDFs and the HTML guide work offline. A first proof build needs access to the public dependencies unless cached. Use Git, GNU coreutils, Python 3.12, and elan with the pinned Lean 4.19.0. Keep the Lake manifest unchanged.

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
paper="$PWD/research/regular-polygons/paper"
src="$PWD/research/regular-polygons/three-piece"
work=$(mktemp -d)
export LEAN_NUM_THREADS=2
```

## English and Japanese papers and offline guide

Use TeX Live with pdfLaTeX, LuaLaTeX, BibTeX, latexmk, AMS-LaTeX, Latin Modern, TikZ, microtype, adjustbox and cleveref. The Japanese edition needs LuaTeX-ja, the ltjsarticle class and Harano Aji fonts. On Debian include texlive-luatex, texlive-lang-japanese, texlive-latex-extra, texlive-pictures, texlive-fonts-recommended and lmodern. The example uses SymPy 1.14.0.

```bash
japanese="$PWD/research/regular-polygons/paper-ja"
(
  export TZ=UTC SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1
  mkdir "$work/tex" "$work/ja"
  cd "$paper"
  latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir="$work/tex" regular-polygons.tex
  python3 check-example.py
  cd "$japanese"
  latexmk -lualatex -interaction=nonstopmode -halt-on-error -outdir="$work/ja" regular-polygons-ja.tex
)
python3 "$paper/make-guide.py" "$work/tex/regular-polygons.aux" "$work/guide.html" --ja-aux "$work/ja/regular-polygons-ja.aux"
```

For a byte comparison on a matching installation, run the following commands. Different TeX distributions or font versions can change pagination and the corresponding page links.

```bash
cmp "$paper/regular-polygons.pdf" "$work/tex/regular-polygons.pdf"
cmp "$japanese/regular-polygons-ja.pdf" "$work/ja/regular-polygons-ja.pdf"
cmp "$paper/proof-guide.html" "$work/guide.html"
```

## Proof, replay and correspondence

The [default module](PolygonDissection.lean) imports both proof entry points. It adds no declarations. The verifier selects those two entry points directly, preserving the original 377-module proof closure. The inherited Lake package version is independent of the manuscript version.

```bash
lake exe cache get
lake build
bash "$src/verify.sh" --replay
bash "$src/measure.sh" "$work/current"
diff -u "$src/current.tsv" "$work/current/summary"
(cd "$work/current" && sha256sum -c --quiet "$src/current.sha256")
bash "$paper/measure-article.sh" "$work/article"
python3 "$paper/check-map.py" "$work/current" "$work/tex/regular-polygons.aux" --article "$work/article"
```

The verifier compares tests and axiom reports to recorded outputs. Omit `--replay` for a shorter run. To check the Japanese numbering, repeat the map check with `"$work/ja/regular-polygons-ja.aux"` in place of the English auxiliary file. The map check uses LaTeX labels, source hashes, declaration ranges and chains of references in proof terms. To inspect one use, search the guide by lemma name or run `gzip -dc "$paper/value-paths.tsv.gz" | grep 'Hex.split_counts'`. See [external checks](research/regular-polygons/paper/external-checks.md) for nanoda, negative controls and lean4checker.

## Optional historical comparison

Only the six-statement comparison needs a separate build of the public triangle–square proof. This build is substantially larger. Use its own project directory.

```bash
old="$work/old"
git clone --depth 1 --branch v1.0.0 https://github.com/kanicoro0/triangle-square-dissection.git "$old"
(
  cd "$old"
  test "$(git rev-parse HEAD)" = 32094203b7074c781eac1f485156bd4259f18b98
  sha256sum -c --quiet SHA256SUMS
  lake exe cache get
  lake build +PolygonDissection
  bash "$src/measure.sh" "$work/public" public
)
lake env lean -s 65536 --run "$src/Compare.lean" "$old/.lake/build/lib/lean" > "$work/comparison.txt"
diff -u "$src/comparison.txt" "$work/comparison.txt"
diff -u "$src/public.tsv" "$work/public/summary"
(cd "$work/public" && sha256sum -c --quiet "$src/public.sha256")
python3 "$paper/check-map.py" "$work/current" "$work/tex/regular-polygons.aux" --article "$work/article" --public "$work/public"
```
