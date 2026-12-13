"""Optional independent checks on the worked example in Figures 1–4.

Use Python 3 and SymPy. All identities and incidences are checked exactly.
Only the final comparison with TikZ decimal coordinates uses a tolerance.
No assertion in the paper relies on this computation.
"""

from collections import Counter
from pathlib import Path
import re
from sympy import Matrix, Rational, sign, simplify, sqrt

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

t = sqrt(3) / 4
r = sqrt(t - t**2)
p = {}
p["A"], p["B"], p["C"] = Matrix([Rational(1, 2), 2*t]), Matrix([0, 0]), Matrix([1, 0])
p["D"], p["E"] = (p["B"] + p["A"]) / 2, (p["A"] + p["C"]) / 2
p["F"], p["G"] = Matrix([r - Rational(1, 4), 0]), Matrix([r + Rational(1, 4), 0])
v, w = Matrix([r, -t]), Matrix([t, r])
for a, b in [("U", "F"), ("V", "E")]:
    p[a] = p["D"] + v * ((p[b] - p["D"]).dot(v) / t)
p["O"], p["d"], p["e"], p["f"], p["g"] = p["B"], p["D"], p["E"] - p["C"], p["F"], p["G"] - p["C"]
p["h"], p["i"], p["j"], p["k"] = p["U"], p["U"] - v, p["U"] - w, p["U"] - v - w
p = {a: z.applyfunc(simplify) for a, z in p.items()}
assert simplify(v.dot(w)) == simplify(v.dot(v) - t) == simplify(w.dot(w) - t) == 0
assert simplify((p["U"] - p["F"]).dot(v)) == simplify((p["V"] - p["E"]).dot(v)) == 0
assert simplify(r/(2*t) - Rational(1, 2)).is_positive and simplify(1 - r/(2*t)).is_positive

# Read the piece cycles in numerical order from the two drawings.
tex = (Path(__file__).parent / "figures/dissection.tex").read_text()
cycles = ["".join(re.findall(r"\(([a-zA-Z])\)", path))
          for path in re.findall(r"\\fill\[[^\]]*\]([^;]*)--cycle;", tex)]
assert cycles == ["BDUF", "ADVE", "FUG", "CGVE", "Odhf", "Odie", "fjg", "Ogke"]
moves = [lambda z: z, lambda z: 2*p["D"] - z, lambda z: 2*p["F"] - z, lambda z: z - p["C"]]
for left, right, move in zip(cycles[:4], cycles[4:], moves, strict=True):
    for a, b in zip(left, right, strict=True):
        assert all(simplify(c) == 0 for c in move(p[a]) - p[b])


def det(x, y):
    return simplify(x[0]*y[1] - x[1]*y[0])


def edges(s):
    return list(zip(s, s[1:] + s[0]))


def oriented(s):
    # Check strict convexity of each of the eight displayed piece copies.
    signs = {sign(det(p[b] - p[a], p[c] - p[a])) for a, b in edges(s) for c in s if c not in (a, b)}
    assert signs == {1} or signs == {-1}
    return s if 1 in signs else s[::-1]


def insert(s, a, x, b):
    assert det(p[x] - p[a], p[b] - p[a]) == 0
    assert sign(simplify((p[x] - p[a]).dot(p[x] - p[b]))) == -1
    return s.replace(a+b, a+x+b)


def check_tiling(pieces, rim, through):
    # Compare the oriented edges after subdividing both placements.
    pieces = [oriented(s) for s in pieces]
    rim = oriented(rim)
    for a, x, b in through:
        if (a, b) in edges(rim):
            k = rim.index(a)
            rim = insert(rim[k:] + rim[:k], a, x, b)
        else:
            matches = [i for i, s in enumerate(pieces) if (a, b) in edges(s)]
            assert len(matches) == 1, (a, x, b)
            i = matches[0]
            k = pieces[i].index(a)
            s = pieces[i][k:] + pieces[i][:k]
            pieces[i] = insert(s, a, x, b)
    directed = Counter(pair for s in pieces for pair in edges(s))
    assert directed - Counter((b, a) for a, b in directed.elements()) == Counter(edges(rim))


check_tiling(cycles[:4], "ABC", ["ADB", "BFC", "FGC", "CEA", "DUV", "GVU"])
check_tiling(cycles[4:], "hikj", ["hdi", "iek", "kgj", "jfh", "fOg"])
positions = [set("".join(side)) for side in (cycles[:4], cycles[4:])]
assert list(map(len, positions)) == [9, 9]
incidences = Counter((a, b) for s, t2 in zip(cycles[:4], cycles[4:]) for a, b in zip(s, t2))
assert incidences == Counter([("A", "O"), ("B", "O"), ("C", "O"),
                               ("U", "h"), ("U", "j"), ("V", "i"), ("V", "k")]
                              + list(zip("DEFG", "defg"))*2)
print("Exact vertex images, convexity, subdivisions, rim cancellation and 15 corner incidences agree")

# Transport a chosen end (the first letter) through every whole pair.
# Upper and lower case keep the two placements separate, with O in the square.
step, owners = {}, {}
for i, (s, t2) in enumerate(zip(cycles[:4], cycles[4:], strict=True)):
    for (a, b), (c, d) in zip(edges(s), edges(t2), strict=True):
        for left, right in [(a+b, c+d), (b+a, d+c)]:
            step[i, left], step[i, right] = (i, right), (i, left)
            for edge in (left, right):
                owners.setdefault(edge, []).append(i)
assert max(map(len, owners.values())) == 2


def path(i, edge):
    assert owners[edge] == [i]
    travel = [(i, edge)]
    while True:
        i, edge = step[i, edge]
        travel.append((i, edge))
        if len(owners[edge]) == 1:
            return travel
        i, = set(owners[edge]) - {i}
        assert (i, edge) not in travel
        travel.append((i, edge))


assert path(1, "AD") == [(1, "AD"), (1, "Od"), (0, "Od"), (0, "BD")]
assert path(1, "AE") == [(1, "AE"), (1, "Oe"), (3, "Oe"), (3, "CE")]
assert path(0, "BF") == [(0, "BF"), (0, "Of")]
assert path(3, "CG") == [(3, "CG"), (3, "Og")]
assert (p["f"][0] > 0) and (p["g"][0] < 0)
print("The three tip paths go through OD, OE' and the straight connection on G'F")

# Positive boundary order on the two banks and their images (Figures 2 and 4).
# i, h, k, j in the drawing denote X2, X1, X4, X3.
pairs = [("UD", "hd"), ("DV", "di"), ("GU", "gj"), ("VG", "kg")]
mu = {}
for piece, (edge, image) in enumerate(pairs):
    assert tuple(edge) in edges(oriented(cycles[piece]))
    assert tuple(image) in edges(oriented(cycles[4 + piece]))
    assert path(piece, edge) == [(piece, edge), (piece, image)]
    assert path(piece, edge[::-1]) == [(piece, edge[::-1]), (piece, image[::-1])]
    for a, b in zip(edge, image, strict=True):
        mu[piece, a] = (piece, b)
        mu[piece, b] = (piece, a)

# Each nonterminal site has two incident ends in this row component.
adj = {}
for site in "DUVGdg":
    a, b = [end for end in mu if end[1] == site]
    adj[a], adj[b] = b, a
unused = set(mu)
walks = []
while unused:
    start = min(unused, key=lambda end: (end in adj, end))
    here = start
    walk = start[1]
    while True:
        unused.remove(here)
        other = mu[here]
        unused.remove(other)
        walk += other[1]
        if other not in adj or adj[other] == start:
            break
        here = adj[other]
    walks.append(walk)
assert sorted(walks) == ["DdD", "GgG", "hUj", "iVk"]
print("The DG component has two odd returns and two odd circuits")

# Check the two orthogonal images at equality in Lemma 3.1. The D rim
# row is fixed. At each interval pair the circuit label comes from the
# common end D or G and the return is unselected. The bank with V is negative.
order = [pairs[i] for i in (1, 0, 3, 2)]
row_image, circuit_image = set(), set()
for a in (0, 1):
    for b in (0, 1):
        row_image.add(tuple(a ^ (b if "g" in image else 0) for _, image in order))
        circuit_image.add(tuple(a if "D" in edge else b for edge, _ in order))
tau = tuple(int("U" in edge) for edge, _ in order)
assert len(row_image) == 4 and row_image == circuit_image
assert all(sum(x*y for x, y in zip(v1, v2)) % 2 == 0 for v1 in row_image for v2 in circuit_image)
assert tau == (0, 1, 0, 1) and tau not in row_image
print("Both binary images coincide at rank two and exclude the sign vector")

drawn = re.findall(r"\\coordinate \((\w)\) at \(([-.\d]+),([-.\d]+)\)", tex)
assert len(drawn) == len(p) == 18
assert max(abs(float(c) - float(d)) for a, x, y in drawn for c, d in zip(p[a], [x, y])) < 1e-8
print("All 18 labelled vertices agree with Figure 1 to within 10^-8 in both coordinates")
