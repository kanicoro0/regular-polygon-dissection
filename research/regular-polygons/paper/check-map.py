"""Check manuscript numbers and source links against the measured term closures."""
import argparse
from collections import defaultdict, deque
import csv
import gzip
import hashlib
from pathlib import Path
import re

here = Path(__file__).resolve().parent
root = here.parents[2]
records = here.parent / "three-piece"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("measurements", type=Path, help="output of three-piece/measure.sh")
parser.add_argument("aux", type=Path, help="regular-polygons.aux from the final TeX run")
parser.add_argument("--article", type=Path, help="optional output of measure-article.sh")
parser.add_argument("--public", type=Path, help="optional public measurement directory")
parser.add_argument("--paths", type=Path, help="also save the full value paths to a new TSV file")
args = parser.parse_args()
if args.paths and not args.article:
    parser.error("--paths requires --article")


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def pinned(filename, public=False):
    folder = args.public if public else args.measurements
    checksums = "public.sha256" if public else "current.sha256"
    hashes = dict(line.split()[::-1] for line in (records / checksums).read_text().splitlines())
    path = folder / filename
    check(hashlib.sha256(path.read_bytes()).hexdigest() == hashes[path.name], f"Changed {path}")
    return path


def load(tag):
    with pinned(tag + ".tsv", tag == "public6").open() as f:
        return {name: (mod, lo, hi) for mod, name, lo, hi, *_ in csv.reader(f, delimiter="\t")}


def shortened(name):
    return name.removeprefix("PolygonDissection.").removeprefix("Research.").removeprefix("RowGraph.")


def link(name, mod, lo, hi):
    return f"[`{shortened(name)}`](../../../{mod.replace('.', '/')}.lean#L{lo}-L{hi})"


labels = dict(re.findall(r"^\\newlabel\{([\w:-]+)\}\{\{([^{}]+)\}", args.aux.read_text(), re.M))
closures = {n: load(n) for n in ("all", "regular", "bound", "candidates", "pair36",
                                 "pair46", "regularTS", "common6", "interior", "essential")}
union = closures["all"]
# Source and line ranges are pinned independently of the article text.
inventory = pinned("all.sources")
check(inventory.read_bytes() == (here / "all.sources").read_bytes(), "Review archive inventory differs")
with inventory.open() as f:
    sources = list(csv.DictReader(f, delimiter="\t"))
for row in sources:
    path = root / (row["module"].replace(".", "/") + ".lean")
    check(hashlib.sha256(path.read_bytes()).hexdigest() == row["sha256"], f"Changed {path}")
listed = {r["module"] for r in sources}
check(listed == set(pinned("all.imports").read_text().splitlines()), "Incomplete import list")
used = {m for m, _, _ in union.values()}
for suffix in (".regular_tiling_contacts", ".SegmentCover.minimal", ".Filling.regular_eq_of_ae"):
    check(not any(n.endswith(suffix) for n in union), f"Auxiliary term now in the 34 roots: {suffix}")
angles = "PolygonDissection.Research.RowGraph.PieceAngles"
check((len(union), len(used), len(listed)) == (3951, 311, 377), "Unexpected closure size")
check(angles not in listed and angles not in used, "PieceAngles status changed")
check(not any(n.endswith(".off_grid") for n in union), "Unexpected off_grid dependency")
check(not any(n.endswith(".Wiring.pinned_bound") for n in closures["pair36"]),
      "Triangle–hexagon now uses the pinned bound")
check(not any(m.startswith(("PolygonDissection.Exterior", "PolygonDissection.DissectionTheorem",
                            "PolygonDissection.InteriorConnectedTheorem",
                            "PolygonDissection.Research.Completion")) for m in listed),
      "Unexpected legacy import")

links = {link(n, *pos): n for n, pos in union.items() if pos[1] != "0"}
found = set()
rows = 0
cited = []
correspondence = (here / "correspondence.md").read_text()
for line in correspondence.splitlines():
    if not line.startswith("| ") or "<br>" not in line:
        continue
    _, desc, tag, cites, _, _ = (t.strip() for t in line.split("|"))
    number, label = desc.split("<br>")
    label, tag = label.strip("`"), tag.strip("`")
    check(number.split()[-1] == labels[label], f"Printed number changed for {label}")
    found.add(label)
    rows += 1
    for ref in cites.split("<br>"):
        check(ref in links, f"Unknown Lean name or wrong location at {label}: {ref}")
        check(links[ref] in closures[tag], f"{links[ref]} missing from {tag}")
        cited.append(links[ref])
required = {key for key in labels if key.startswith(("thm:", "lem:", "prop:", "cor:"))}
check(required and required <= found, f"Unmapped results {sorted(required - found)}")
check((rows, len(cited), len(set(cited))) == (72, 212, 212), "Changed set of table links")
print(f"Checked {rows} rows, {len(cited)} source links, all {len(required)} numbered results")
print("PieceAngles absent from both import and term closures. No legacy terminal or certificate imports.")

# Bind Table 2 to the same six pairs checked by Compare.lean.
if args.public:
    def six(family):
        lines = (records / (family + ".lean.in")).read_text().splitlines()
        return next(line.split()[2:] for line in lines if line.startswith(f'#closure "{family}6" '))

    matches = [tuple(s.split()[2::2]) for s in (records / "comparison.txt").read_text().splitlines()
               if s.startswith("same type ")]
    check(len(matches) == 6 and set(matches) == set(zip(six("public"), six("common"), strict=True)),
          "Different theorem selection in the size comparison")

    def counts(tag):
        with pinned(tag + ".sources", tag == "public6").open() as f:
            rows = list(csv.DictReader(f, delimiter="\t"))
        used = [r for r in rows if int(r["constants"])]
        return (sum(int(r["constants"]) for r in rows), sum(int(r["covered"]) for r in rows),
                len(used), sum(int(r["source"]) for r in used), len(rows), sum(int(r["source"]) for r in rows))

    old, new = counts("public6"), counts("common6")
    tex = (here / "verification.tex").read_text()
    cells = [line.split(" & ")[1:] for line in tex.splitlines() if " & " in line and line.endswith(r"\%\\")]
    check(cells == [[f"{x:,}", f"{y:,}", f"{y/x:.2%}".replace("%", r"\%") + r"\\"]
                    for x, y in zip(old, new)], "Table 2 disagrees with the two source inventories")
    public = load("public6")
    missing = [n for n, (_, lo, _) in public.items() if lo == "0"]
    check((len(missing), sum(bool(re.search(r"\._proof_\d+$", n)) for n in missing),
           sum(lo == "0" for _, lo, _ in closures["common6"].values())) == (40305, 40057, 631),
          "Counts of unlocated declarations changed")
    print("Table 2 matches the six theorem pairs, all six measurements and the rounded ratios.")

if args.article:
    # Includes the four client statements as roots but counts only PD declarations.
    with (args.article / "article.tsv").open() as f:
        article = {name: (m, i, j) for m, name, i, j, *_ in csv.reader(f, delimiter="\t")}
    common = article.keys() & union.keys()
    extra = article.keys() - union.keys()
    check((len(article), len(common), len(extra)) == (3876, 3869, 7), "Article closure changed")
    check(len({m for m, _, _ in article.values()}) == 308, "Article module count changed")
    check(all(article[n] == union[n] for n in common), "Article source locations differ")
    check((args.article / "article.imports").read_text().splitlines() == sorted(listed | {"Statements"}),
          "Article imports changed")
    for n in extra:
        check(link(n, *article[n]) in correspondence, f"Missing additional declaration {n}")
    only_audit = {shortened(n) for n in set(cited) - common}
    check(only_audit == {"RegularHull.no_three", "RegularHull.no_three_interior",
                         "TriangleSquare.Simple.normalized", "TriangleSquare.InteriorConnected.normalized",
                         "regular_polygon_four_ae", "regular_polygon_four_of_preconnected"},
          "Different specialization links")
    print(f"Article shares {len(common)} PD dependencies and {len(set(cited) & common)} table links"
          f" with the 34 roots. Checked {len(extra)} additional PD links.")

    # Compare the full dependency search with search along value edges only.
    # Count a selected root itself at distance zero. No imports count as edges.
    ref_file = args.article / "article.refs"
    check(hashlib.sha256(ref_file.read_bytes()).hexdigest() ==
          "a875fe13f967f977377a16cbf3fec4f4d6b920b5c96a597795f5f7c2aa3f6ed3",
          "Direct reference table changed")
    graph = defaultdict(list)
    with ref_file.open() as f:
        for source, kind, target in csv.reader(f, delimiter="\t"):
            graph[source].append((kind, target))

    def paths(start, only_values):
        # Sorted input gives a deterministic shortest route.
        result = {start: [start]}
        queue = deque([start])
        while queue:
            name = queue.popleft()
            for kind, target in graph[name]:
                if target in result or (only_values and kind != "value"):
                    continue
                result[target] = result[name] + [target]
                queue.append(target)
        return result

    inputs = (records / "all.lean.in").read_text().splitlines()
    main = next(line.split()[2:] for line in inputs if line.startswith('#closure "all" '))
    clients = re.findall(r"^'([^']+)'", (here / "statements.txt").read_text(), re.M)
    check((len(main), len(clients)) == (34, 5), "Wrong root selection")
    landmarks = set(cited) | extra
    client_terms = set(clients[:4]) | {f"RegularPolygonPaper.many._proof_{i}" for i in range(1, 8)}
    lines = ["root\ttarget\tsteps\tvalue path"]
    for starts, expected in ((main, union), (clients, article)):
        seen, used, count = set(), set(), 0
        for start in starts:
            full, values = paths(start, False), paths(start, True)
            reached = full.keys() & landmarks
            if starts == clients:
                title = start.removeprefix("RegularPolygonPaper.").removeprefix("PolygonDissection.Research.Filling.")
                visits = len(full.keys() & expected.keys())
                check(f"| `{title}` | {visits:,} | {len(reached):,} |" in correspondence,
                      f"Individual article counts differ for {start}")
            check(reached == values.keys() & landmarks, f"Type-only landmark from {start}")
            seen.update(full)
            used.update(reached)
            count += len(reached)
            for n in sorted(reached):
                chain = " -> ".join(values[n])
                lines.append(f"{start}\t{n}\t{len(values[n]) - 1}\t{chain}")
        local = set() if starts == main else client_terms
        check(seen == expected.keys() | local, "Edges do not recover the measured closure")
        check(used == landmarks & expected.keys(), "Missing value path")
        print(f"{len(starts)} roots: {count} value paths to {len(used)} distinct landmarks")
    check(len(lines) == 5136, "Unexpected number of paths")
    samples = correspondence.split("## Following a proof term")[1].split("## Details")[0]
    routes = {" → ".join(shortened(n) for n in row.split("\t")[3].split(" -> "))
              for row in lines[1:]}
    examples = [chain for block in re.findall(r"```text\n(.*?)```", samples, re.S)
                for chain in block.strip().split("\n\n")]
    check(len(examples) == 4 and all(" ".join(chain.split()) in routes for chain in examples),
          "The four examples in the map do not match the value paths")
    table = ("\n".join(lines) + "\n").encode()
    if args.paths:
        with args.paths.open("xb") as f:
            f.write(table)
    with gzip.open(here / "value-paths.tsv.gz", "rb") as f:
        check(f.read() == table, "Archived proof paths changed")
