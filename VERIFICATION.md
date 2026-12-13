# Verification record for version 1.0.0

The library is the [377-source import closure](research/regular-polygons/paper/all.sources) of the two entry points. The source hashes and pinned package files match the separate Lean 4.19.0 / Mathlib v4.19.0 build. The full replay used the 377 proof modules preserved byte-for-byte in [b47ef653](https://github.com/kanicoro0/regular-polygon-dissection/commit/b47ef65362115847c70363329fba4224ed636c45). The revision updates the article and documentation and adds an import-only [root](PolygonDissection.lean). Plain `lake build` succeeded with the pinned dependencies and cached proof modules. The replay and external kernel results below refer to the unchanged proof sources, whose hashes appear in both the source inventory and [SHA256SUMS](SHA256SUMS). For commands see [reproduction](REPRODUCING.md).

## What was checked

Claude performed the separate AI audit described in Section 11, including a build from source, Lean module replay and nanoda checks. The accompanying logs document the reproduction of these checks. Neither automated audit constitutes mathematical peer review.

* The [subset build log](research/regular-polygons/paper/minimal.log.gz) records a clean project build, linter warnings, tests, dependency measurements and replay. The 34 selected roots reach 3,951 project declarations in 311 defining modules. Replay skipped none. [lean4checker](research/regular-polygons/paper/lean4checker.log.gz) separately replayed all 377 modules using Lean.
* The [axiom audit](research/regular-polygons/three-piece/audit.txt) selects 178 declarations in 16 modules and reaches 3,910 project declarations. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The [tests](research/regular-polygons/three-piece/tests.txt) include reversed placements, unequal scales and slit examples.
* The [article statements](research/regular-polygons/paper/Statements.lean) and the minimum theorem reach 3,876 library declarations in 308 defining modules. The [types](research/regular-polygons/paper/article-types.txt) and [axiom report](research/regular-polygons/paper/statements.txt) describe the precise hypotheses.
* Nanoda independently checked the exports of the 34 roots and the five article targets, respectively 46,219 and 46,147 declarations including upstream dependencies. These sets overlap. See [tool revisions and export hashes](research/regular-polygons/paper/external-checks.md), [results](research/regular-polygons/paper/minimal-extra.log.gz) and [export log](research/regular-polygons/paper/minimal-export.log.gz). This checks the exported terms. The translation of the problem and the fidelity of the export require separate assessment.

## Historical comparison

For [six identical triangle–square statement types](research/regular-polygons/three-piece/comparison.txt), compare row public6 in the [previous measurements](research/regular-polygons/three-piece/public.tsv) with common6 in the [current measurements](research/regular-polygons/three-piece/current.tsv). Project declarations decrease from 82,222 to 2,720, defining modules from 2,477 to 231 and full source lines in those modules from 140,451 to 33,337. Generated declarations count. These figures measure implementation size and depend on file boundaries and elaboration.

## Publication checks

The final PDF has 31 pages, nine figures, two tables and 22 references. Under TeX Live 2025/dev (Debian), pdfTeX 1.40.26 and BibTeX 0.99d, three manual pdfLaTeX passes with BibTeX after the first pass gave the same PDF as latexmk. All 250 internal links resolve. The 23 external addresses were checked as strings. The worked example passed the exact checks and drawing comparison.

The [map](research/regular-polygons/paper/correspondence.md) covers 37 numbered results with 72 rows, 212 source links and seven extra article references. The offline guide reproduces 219 excerpts and 697 paths from the five article targets. These are syntactic checks of references. They cannot establish equivalence between prose and formal mathematics.
