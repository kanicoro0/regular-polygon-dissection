# A four-piece lower bound for dissections between noncongruent regular polygons

[English PDF](research/regular-polygons/paper/regular-polygons.pdf) · [日本語版 PDF](research/regular-polygons/paper-ja/regular-polygons-ja.pdf) · [English TeX](research/regular-polygons/paper/regular-polygons.tex) · [日本語版 TeX](research/regular-polygons/paper-ja/regular-polygons-ja.tex) · [Lean statements](research/regular-polygons/paper/Statements.lean) · [Reproduce the checks](REPRODUCING.md)

**Two regular polygons admit a common dissection into at most three pieces exactly when they are congruent.** The polygonal pieces and their interiors must be connected. Holes are allowed, and each piece may be reflected independently. The classical triangle-to-square construction attains four.

For different side counts $m,n$ and $k$ simple polygonal pieces, we prove

$$4k \ge m+n+6-\max\{\gcd(m,n),\gcd(m-2,4)+\gcd(n-2,4)\}.$$

For sets whose boundaries are covered by finitely many segments, Theorem 1.3 bounds the **total number of interior components**. For covers and disjointness up to null sets it counts these components after regularization. Several components may share one label.

## Explore the proof

The [correspondence table](research/regular-polygons/paper/correspondence.md) links the argument to the [Lean library](PolygonDissection/). For offline reading, open [proof-guide.html](research/regular-polygons/paper/proof-guide.html) locally. It links to the corresponding pages in both PDFs. Keep the two paper folders together.

From the project root with Lean 4.19.0 and Git installed, run

```bash
lake exe cache get
lake build
bash research/regular-polygons/three-piece/verify.sh
```

Version 1.1.0 · [Previous version (1.0.0)](https://github.com/kanicoro0/regular-polygon-dissection/tree/db791691dcbcafdbe956aa5180030a7655a14638) · AI-assisted research under human direction · Mathematical peer review pending.

[Verification](VERIFICATION.md) · [Checksums](SHA256SUMS) · [Citation](CITATION.md) · [Attribution](ATTRIBUTION.md) · [Licenses](LICENSE.md)
