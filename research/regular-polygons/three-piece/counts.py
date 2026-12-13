"""Summarize kernel dependency tables. Run from the measured source tree."""
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import hashlib
import sys


@lru_cache(None)
def source(module):
    return Path(*module.split(".")).with_suffix(".lean").read_bytes()


def height(mod):
    b = source(mod)
    return b.count(b"\n") + int(bool(b) and not b.endswith(b"\n"))


def summary(table):
    modules = Counter()
    covered = defaultdict(set)
    names = set()
    thms = internal = missing = 0
    for line in table.read_text().splitlines():
        mod, name, lo, hi, thm, aux = line.split("\t")
        assert name not in names and mod.startswith("PolygonDissection."), line
        names.add(name)
        modules[mod] += 1
        internal += int(aux == "true")
        thms += int(thm == "true")
        lo, hi = int(lo), int(hi)
        if lo == 0:
            missing += 1
        else:
            assert 1 <= lo <= hi <= height(mod), line
            covered[mod].update(range(lo, hi + 1))
    imp = set(table.with_suffix(".imports").read_text().splitlines())
    assert set(modules) <= imp
    body = ["module\tconstants\tcovered\tsource\tsha256"]
    for m in sorted(imp):
        body.append(f"{m}\t{modules[m]}\t{len(covered[m])}\t{height(m)}\t"
                    + hashlib.sha256(source(m)).hexdigest())
    table.with_suffix(".sources").write_text("\n".join(body) + "\n")
    return [table.stem, len(names), thms, internal, missing, sum(map(len, covered.values())),
            len(modules), sum(map(height, modules)), len(imp), sum(map(height, imp))]


def subterms(table):
    data = [s.split("\t") for s in table.read_text().splitlines()]
    decls = table.with_suffix(".tsv").read_text().splitlines()
    assert [r[:2] for r in data] == [s.split("\t")[:2] for s in decls]
    types = sum(int(r[2]) for r in data)
    values = sum(int(r[3]) for r in data)
    largest = max(data, key=lambda r: int(r[3]))
    return [table.stem, len(data), types, values, types + values, largest[3], largest[1]]


def share(target, others):
    """Partition one root set by whether a second set uses each declaration."""
    other = {s.split("\t")[1] for p in others for s in p.read_text().splitlines()}
    total = common = 0
    lines, used = set(), set()
    for row in target.read_text().splitlines():
        m, name, lo, hi, _, _ = row.split("\t")
        total += 1
        span = {(m, i) for i in range(int(lo), int(hi) + 1) if i}
        lines.update(span)
        if name in other:
            common += 1
            used.update(span)
    print("target", "against", "shared", "lines", "onlyTarget", "extraLines", sep="\t")
    print(target.stem, "+".join(p.stem for p in others), common, len(used), total - common,
          len(lines - used), sep="\t")


if __name__ == "__main__" and sys.argv[1:2] == ["--nodes"]:
    print("roots", "constants", "types", "values", "total", "maxValue", "largest", sep="\t")
    for arg in sys.argv[2:]:
        print(*subterms(Path(arg)), sep="\t")
elif __name__ == "__main__" and sys.argv[1:2] == ["--share"]:
    if len(sys.argv) < 4:
        raise SystemExit("usage: counts.py --share target.tsv other.tsv ...")
    share(Path(sys.argv[2]), [Path(s) for s in sys.argv[3:]])
elif __name__ == "__main__":
    print("roots", "constants", "theorems", "internal", "noRange", "covered",
          "modules", "source", "imports", "importLOC", sep="\t")
    for arg in sys.argv[1:]:
        print(*summary(Path(arg)), sep="\t")
