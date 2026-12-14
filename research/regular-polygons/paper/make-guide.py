"""Build the offline reading copy of the paper-to-Lean table. Run check-map.py first."""
import argparse
import csv
import gzip
import hashlib
from html import escape
from pathlib import Path
import re

here = Path(__file__).resolve().parent
root = here.parents[2]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("aux", type=Path, help="the final regular-polygons.aux")
parser.add_argument("output", type=Path, help="new .html file to write")
parser.add_argument("--ja-aux", required=True, type=Path, help="the final regular-polygons-ja.aux")
args = parser.parse_args()
labels = {label: (number, page, title) for label, number, page, title in re.findall(
    r"^\\newlabel\{([\w:-]+)\}\{\{([^{}]+)\}\{(\d+)\}\{([^{}]*)\}", args.aux.read_text(), re.M)}
ja = {label: (number, page) for label, number, page in re.findall(
    r"^\\newlabel\{([\w:-]+)\}\{\{([^{}]+)\}\{(\d+)\}", args.ja_aux.read_text(), re.M)}
manuscript = (here / "correspondence.md").read_text()
with (here / "all.sources").open() as f:
    hashes = {r["module"].replace(".", "/") + ".lean": r["sha256"]
              for r in csv.DictReader(f, delimiter="\t")}


def short(name):
    return name.removeprefix("PolygonDissection.").removeprefix("Research.").removeprefix("RowGraph.")


# Show the route from each paper statement that reaches a target.
# The six other targets are themselves roots of the original audit.
origins = {line.split("'")[1] for line in (here / "statements.txt").read_text().splitlines()}
routes = {}
targets = set()
with gzip.open(here / "value-paths.tsv.gz", "rt", encoding="utf-8") as f:
    for r in csv.DictReader(f, delimiter="\t"):
        targets.add(r["target"])
        if r["root"] in origins:
            names = r["value path"].split(" -> ")
            routes.setdefault(short(r["target"]), []).append(names)
if len(routes) != 213 or sum(map(len, routes.values())) != 697:
    raise ValueError("Unexpected set of article references")

source_link = re.compile(r"\[`([^`]+)`\]\(\.\./\.\./\.\./(PolygonDissection/[\w/]+\.lean)#L(\d+)-L(\d+)\)")
seen = set()


def route(names):
    def item(n):
        text = escape(short(n))
        if n == names[-1]:
            return text
        if n in targets:
            return f'<a href="#term-{text}">{text}</a>'
        if n in origins:
            return f'<a href="#claims">{text}</a>'
        return text
    return " → ".join(map(item, names))


def excerpt(match):
    name, file, start, end = match.groups()
    src = (root / file).read_bytes()
    if file not in hashes or hashlib.sha256(src).hexdigest() != hashes[file]:
        raise ValueError(file)
    lines = src.decode("utf-8").splitlines()
    if not 1 <= int(start) <= int(end) <= len(lines) or name in seen:
        raise ValueError(name)
    seen.add(name)
    code = "\n".join(lines[int(start)-1:int(end)])
    paths = "".join(f"<li>{route(p)}</li>" for p in routes.get(name, []))
    use = ("<h4>Reference paths from the article</h4><ul>" + paths + "</ul>" if paths
           else "<p>This is one of the six specializations in the audit only.</p>")
    return (f'<details id="term-{escape(name)}"><summary><code>{escape(name)}</code></summary>'
            f'<p class="place">{escape(file)} &nbsp; lines {start}–{end}</p>'
            f'<pre>{escape(code)}</pre>{use}</details>')


def pdf(label):
    number, page, _ = labels[label]
    ja_number, ja_page = ja[label]
    if ja_number != number:
        raise ValueError(f"Different numbers for {label}")
    return (f'<a class="page" href="regular-polygons.pdf#page={page}">English p. {page}</a>'
            f'<a class="page" lang="ja" href="../paper-ja/regular-polygons-ja.pdf#page={ja_page}">日本語 {ja_page}頁</a>')


# Preserve row order within each section, putting the proof of Theorem 1.3
# alongside the statements of its two parts. Keep all original page numbers.
groups = {}
for line in manuscript.splitlines():
    if not line.startswith("| ") or "<br>" not in line:
        continue
    _, article, _, links, text, _ = map(str.strip, line.split("|"))
    display, key = article.split("<br>")
    key = key.strip("`")
    number, _, title = labels[key]
    if not display.endswith(" " + number):
        raise ValueError(key)
    part = number.split(".")[0]
    rows = groups.setdefault(part, {}).setdefault(key, [])
    if not rows:
        if not key.startswith("eq:") and title:
            display += " · " + title
        rows.append(f'<h3 id="{key}">{escape(display)} {pdf(key)}</h3>')
    rows.append(f"<p>{escape(text)}</p>")
    for ref in links.split("<br>"):
        rows.append(excerpt(source_link.fullmatch(ref)))

extra = ["<p>The original audit covered 34 statements. These seven declarations are "
         "additional dependencies of the statements checked for the paper.</p>"]
for line in manuscript.split("## Two choices of statements")[1].split("## Following")[0].splitlines():
    if line.startswith("| ["):
        _, ref, text, _ = map(str.strip, line.split("|"))
        extra += [f"<p>{escape(text)}</p>", excerpt(source_link.fullmatch(ref))]
if len(seen) != 219 or not routes.keys() <= seen or sum(map(len, groups.values())) != 54:
    raise ValueError("Incomplete source guide")

index = {"claims": "Article statements"}
body = ['<h2 id="claims">Article statements</h2>']
for title, file in [("The four Lean statements and their proofs", "Statements.lean"),
                    ("Five types printed by nanoda with proof bodies suppressed", "article-types.txt")]:
    body.append(f'<details><summary>{title}</summary><pre>{escape((here/file).read_text())}</pre></details>')
for part in [str(i) for i in range(1, 12)] + ["A"]:
    key = "s" + part
    section = next(k for k, v in labels.items() if k.startswith("sec:") and v[0] == part)
    heading = labels[section][2]
    index[key] = part + " · " + escape(heading)
    body.append(f'<h2 id="{key}">{index[key]} {pdf(section)}</h2>')
    for rows in groups[part].values():
        body.extend(rows)
index["extras"] = "Seven additional dependencies"
nav = "\n".join(f'<a href="#{key}">{title}</a>' for key, title in index.items())
body += ['<h2 id="extras">Seven additional dependencies</h2>', *extra]
head = """<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Regular polygons · Correspondence between the paper and Lean</title>
<style>
* {box-sizing:border-box}
body {margin:0 auto; max-width:80rem; padding:1.5rem; display:grid; gap:3rem;
      grid-template-columns:16rem minmax(0,1fr); background:#fff; color:#162f42;
      font:1.08rem/1.54 Georgia,serif; overflow-wrap:anywhere}
nav, summary, .page, .place, h4 {font: .94rem/1.46 system-ui,sans-serif}
nav {position:sticky; top:1.5rem; height:max-content; max-height:92vh; overflow:auto}
nav a {display:block; padding:.34rem .5rem; text-decoration:none}
nav a:hover, summary:hover, :target {background:#fff1d6}
a {color:#005956; text-underline-offset:.16rem}
h1,h2,h3 {line-height:1.2; scroll-margin-top:.75rem}
h1 {font-size:clamp(1.9rem,4vw,2.7rem); font-weight:normal}
h2 {margin:2.5rem 0 .8rem; padding-top:.9rem; border-top:2px solid #006961}
h3 {margin:2rem 0 .6rem; color:#8d381c}
h4,.place {margin:.7rem 0 .3rem}
p {max-width:75ch; margin:.8rem 0}
summary {cursor:pointer; padding:.46rem .65rem; border-left:3px solid #006961; background:#edf5f4}
.page {margin-left:.3rem; white-space:nowrap}
details {margin:.24rem 0}
pre,code,li {font:.9rem/1.48 ui-monospace,monospace}
pre {white-space:pre-wrap; tab-size:2; background:#f5f6f7; padding:.8rem}
ul {padding-left:1.3rem; margin-top:.3rem}
li {padding:.3rem 0}
@media(max-width:55rem){body{display:flex;flex-direction:column;padding:1rem;gap:0}
nav{position:static;max-height:none;order:1} main{display:contents}
header{order:0} main>*:not(header){order:2} nav a{padding:.25rem 0}}
</style>
<body>
"""
intro = """<main><header>
<p class="place">REGULAR POLYGONS &nbsp; / &nbsp; LEAN 4.19.0 &nbsp; / &nbsp; v1.1.0</p>
<h1>From the paper to the proof</h1>
<p>A guide to <em><a href="regular-polygons.pdf">A four-piece lower bound for
dissections between noncongruent regular polygons</a></em> · <a lang="ja" href="../paper-ja/regular-polygons-ja.pdf">日本語版</a></p>
<p>Open a declaration to read its source and see how the paper’s statements refer to it.
Each arrow follows a constant in the preceding value. A linked name leads to the
corresponding excerpt. Names omit common namespace prefixes.
The excerpts depend on their surrounding files. These paths check references, leaving the
mathematical correspondence for the reader to judge.</p>
<p>For instance, compare the <a href="#term-Hex.split_counts">count of split sides</a>
with the <a href="#term-Diagram.new_corner_six">new corner on each piece</a>.
The former uses the diameter and interference arguments. The latter uses area.</p>
<p class="place">All excerpts are included. For page links keep the
<code>paper</code> and <code>paper-ja</code> folders together.</p>
</header>"""
with args.output.open("x", encoding="utf-8") as f:
    print(head, '<nav aria-label="Contents">', nav, "</nav>", intro, *body,
          "</main></body></html>", sep="\n", file=f)
