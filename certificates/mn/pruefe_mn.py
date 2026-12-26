"""Second check of the certificate for all m and n, without Lean (NumPy, exact 64-bit integers).

Reads the integer functions from BookCrossing/Flag/Data.lean and tests for all cyclic orders of three vertices a and four vertices b
and all 3^12 choices of the pages of the twelve edges that

    sum over all 144 ways to name the vertices of
        [ A * crossing(a0 b0, a1 b1) - A / 18 - K * (3 * same(a0 b0, a0 b1) - 1) * (3 * same(a1 b2, a1 b3) - 1) - T1 - T2 - T3 ]  >= 0,

where same(...) is 1 if the two edges are on the same page, and T1, T2, T3 are the products of the functions for two further vertices or pairs
of vertices (see Section 8 of the paper). In the Lean files the product with K is multiplied out: B = A / 18 + K, P = 6 K, Q = 9 K.
The names of the pages do not matter, so the page of the first edge can be 0 and the first other page can be 1.
Call: python3 pruefe_mn.py [path of Data.lean]"""
import itertools, os, re, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..", "BookCrossing", "Flag", "Data.lean")
text = open(path).read()
A = int(re.search(r"def cA : Nat := (\d+)", text).group(1))
B = int(re.search(r"def cB : Nat := (\d+)", text).group(1))
P = int(re.search(r"def cP : Nat := (\d+)", text).group(1))
Q = int(re.search(r"def cQ : Nat := (\d+)", text).group(1))
K = int(re.search(r"def cK : Nat := (\d+)", text).group(1))
assert 18 * B == A + 18 * K and P == 6 * K and Q == 9 * K
start = time.time()

# the functions: rows of numbers with 16 bits, u + 2^15
ROWS = {}
for name, block in re.findall(r"^def (d[abcd]_\d+) : List \(List Nat\) := \[\n(.*?)\]\n", text, re.M | re.S):
    rows = [[int(x, 16) for x in re.findall(r"0x[0-9a-f]+", line)] for line in block.split("\n") if "0x" in line]
    pages = 27 if name[1] in "ab" else 81
    ROWS[name] = np.array([[((x >> (16 * k)) & 65535) - 32768 for x in row for k in range(pages)] for row in rows], dtype=np.int64)


def names_of(table):
    """entries of a list of lists in the order of the file: name or None"""
    body = re.search(r"^def " + table + r" : [^=]*:= (\[.*?\])\n(?=\n|def |end )", text, re.M | re.S).group(1)
    return [x if x != "[]" else None for x in re.findall(r"d[abcd]_\d+|\[\]", body)]


def gram(name):
    """matrix of the sums of products; every entry is smaller than 2^38"""
    return None if name is None else ROWS[name].T @ ROWS[name]


GRAM1 = [[gram(x) for x in names_of(t)] for t in ("tab1a", "tab1b")]
GRAM2 = [gram(x) for x in names_of("tab2")]
GRAM3 = [gram(x) for x in names_of("tab3")]
print("functions:", sum(len(x) for x in ROWS.values()), " largest value:", max(np.abs(x).max() for x in ROWS.values()), flush=True)


def cyc(x, y, z):
    return x < y < z or y < z < x or z < x < y


def order(points, o):
    """do the points lie on the circle in this order (o = 0) or in the opposite one (o = 1)?"""
    p = [(x - points[0]) % 7 if o == 0 else (points[0] - x) % 7 for x in points]
    return all(s < t for s, t in zip(p, p[1:]))


def gap(points, o, z):
    """number of the arc between consecutive points that contains z"""
    f = (lambda x: (x - points[0]) % 7) if o == 0 else (lambda x: (points[0] - x) % 7)
    return sum(f(x) < f(z) for x in points[1:])


def gap2(points, o, x, y):
    """number for the arcs that contain x and y; if both are in the same arc, their order counts"""
    g, h = gap(points, o, x), gap(points, o, y)
    f = (lambda p: (p - points[0]) % 7) if o == 0 else (lambda p: (points[0] - p) % 7)
    return 2 * g + (0 if f(x) < f(y) else 1) if g == h else 6 + 2 * g + (0 if h == (g + 1) % 3 else 1)


# all choices of the pages up to their names
F = np.array(list(itertools.product(range(3), repeat=11)), dtype=np.int64)
F = np.hstack([np.zeros((len(F), 1), np.int64), F])
first = np.argmax(F > 0, axis=1)
F = F[(F.max(axis=1) == 0) | (F[np.arange(len(F)), first] == 1)].reshape(-1, 3, 4)      # F[:, i, j] = page of a_i b_j


def rename(root, s):
    """names of the pages: the page of the first fixed edge is 0, the next other page that occurs at the fixed edges is 1.
    If there is none, the two other pages get their names in the two possible ways s = 1, 2."""
    c0 = root[:, 0]
    second = (c0 + s) % 3
    for k in range(root.shape[1] - 1, 0, -1):
        second = np.where(root[:, k] != c0, root[:, k], second)
    new = np.full((len(root), 3), 2, np.int64)
    r = np.arange(len(root))
    new[r, second] = 1
    new[r, c0] = 0
    return new, (root == c0[:, None]).all(axis=1)


def code(columns):
    x = 0
    for c in columns:
        x = 3 * x + c
    return x


def add(total, grams, root, g, left, h, right, npages):
    """subtracts the products for the fixed edges 'root' and the pages 'left', 'right' at the further vertices"""
    r = np.arange(len(root))
    for s in (1, 2):
        new, constant = rename(root, s)
        N = lambda c: new[r, c]
        t = code([N(root[:, k]) for k in range(root.shape[1])])
        i, j = g * npages + code([N(c) for c in left]), h * npages + code([N(c) for c in right])
        for v in np.unique(t):
            if grams[v] is None:
                continue
            m = (t == v) & (constant if s == 2 else True)
            total[m] -= grams[v][i[m], j[m]]


worst = None
tight, positive = 0, None
for X in ((0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 4)):            # up to rotation, all positions of three vertices on seven places
    Y = [p for p in range(7) if p not in X]
    total = np.full(len(F), -144 * B, np.int64)
    for i in itertools.permutations(range(3)):
        for j in itertools.permutations(range(4)):
            x, y, c = [X[k] for k in i], [Y[k] for k in j], F[:, i][:, :, j]
            if cyc(x[0], x[1], y[0]) != cyc(x[0], y[1], y[0]):
                total += A * (c[:, 0, 0] == c[:, 1, 1])
            total += P * (c[:, 0, 0] == c[:, 0, 1]) - Q * ((c[:, 0, 0] == c[:, 0, 1]) & (c[:, 1, 2] == c[:, 1, 3]))
            for o in (0, 1):
                for w, pts in enumerate(([x[0], x[1], x[2], y[0], y[1]], [x[0], x[1], y[0], x[2], y[1]])):
                    if order(pts, o):
                        add(total, GRAM1[w], c[:, :, :2].reshape(-1, 6), gap(pts, o, y[2]), c[:, :, 2].T, gap(pts, o, y[3]), c[:, :, 3].T, 27)
                pts = [x[0]] + y
                if order(pts, o):
                    add(total, GRAM2, c[:, 0], gap(pts, o, x[1]), c[:, 1].T, gap(pts, o, x[2]), c[:, 2].T, 81)
                pts = [x[0], y[0], y[1]]
                if order(pts, o):
                    pages = lambda k, l: [c[:, k, 0], c[:, k, 1], c[:, 0, l], c[:, k, l]]
                    add(total, GRAM3, c[:, 0, :2], gap2(pts, o, x[1], y[2]), pages(1, 2), gap2(pts, o, x[2], y[3]), pages(2, 3), 81)
    m = int(total.min())
    worst = m if worst is None else min(worst, m)
    tight += int((total == 0).sum())
    positive = min([int(total[total > 0].min())] + ([positive] if positive is not None else []))
    print("a at", X, " smallest sum:", m, " time:", round(time.time() - start, 1), "s", flush=True)
print("All sums nonnegative:", worst >= 0)
print("cases with equality:", tight, "  smallest positive sum:", positive)
print("kappa = 18 K / A =", 18 * K / A, "  lower bound: (m^2 - 3 m)(n^2 - 3 n) / 36 - (m + n)^2 *", A / (288 * K))
sys.exit(0 if worst >= 0 else 1)
