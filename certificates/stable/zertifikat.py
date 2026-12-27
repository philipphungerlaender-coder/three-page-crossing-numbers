"""Evaluation of the certificates in exact integers (NumPy). Used by pruefe_mn.py and pruefe_stable.py.

A certificate consists of integer functions for two further vertices or pairs of vertices next to some fixed ones (Section 4 of the paper).
`Certificate(path, ...)` reads them from a Lean file, `Certificate.sums(X, F)` returns for the drawings of K_{3,4} with the three vertices a at the
positions X (out of 0, ..., 6 on the circle) and the pages F[:, i, j] of the edges a_i b_j the sums over all 144 ways to name the vertices of

    A * crossing(a0 b0, a1 b1) - B + P * same(a0 b0, a0 b1) - Q * same(a0 b0, a0 b1) * same(a1 b2, a1 b3) - T1 - T2 - T3,

where same(...) is 1 if the two edges are on the same page and T1, T2, T3 are the products of the functions."""
import ast, itertools, re
import numpy as np

# up to rotation, all positions of three vertices a on seven places (the numbers 0, ..., 4 of the cyclic orders in the Lean files)
ORDERS = ((0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 4))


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


class Certificate:
    def __init__(self, path, rows, tables, constants):
        """rows: pattern for the names of the lists of functions, tables: names of the four tables (None if missing), constants: A, B, P, Q (names or numbers)"""
        text = open(path).read()
        value = lambda c: c if isinstance(c, int) else int(re.search(r"def " + c + r" : Nat := (\d+)", text).group(1))
        self.A, self.B, self.P, self.Q = map(value, constants)
        self.rows = {}
        for name, block in re.findall(r"^def (" + rows + r") : List \(List Nat\) := \[\n(.*?)\]\n", text, re.M | re.S):
            lines = [[int(x, 16) for x in re.findall(r"0x[0-9a-f]+", line)] for line in block.split("\n") if "0x" in line]
            pages = 27 if name[1] in "ab" else 81                                  # numbers with 16 bits, u + 2^15
            self.rows[name] = np.array([[((x >> (16 * k)) & 65535) - 32768 for x in row for k in range(pages)] for row in lines], dtype=np.int64)
        gram = lambda name: self.rows[name].T @ self.rows[name]                    # sums of products, smaller than 2^38

        def table(name, parts):
            """list of the matrices; for the five fixed vertices of T1, the file contains nine lists with up to 27 entries, trailing empty ones are left out"""
            if name is None:
                return None
            body = re.search(r"^def " + name + r" : [^=]*:= (\[.*?\])\n(?=\n|def |end )", text, re.M | re.S).group(1)
            lists = ast.literal_eval(re.sub(rows, lambda m: repr(m.group(0)), body))
            if parts == 1:
                lists = [lists]
            return [None if x == [] else gram(x) for part in lists for x in part + [[]] * (27 - len(part))]
        self.t1 = [table(t, 9) for t in tables[:2]]
        self.t2, self.t3 = table(tables[2], 1), table(tables[3], 1)

    def add(self, total, grams, root, g, left, h, right, npages):
        """subtracts the products for the fixed edges 'root' and the pages 'left', 'right' at the further vertices"""
        r = np.arange(len(root))
        for s in (1, 2):
            new, constant = rename(root, s)
            N = lambda c: new[r, c]
            t = code([N(root[:, k]) for k in range(root.shape[1])])
            i, j = g * npages + code([N(c) for c in left]), h * npages + code([N(c) for c in right])
            for v in np.unique(t):
                if v >= len(grams) or grams[v] is None:
                    continue
                m = (t == v) & (constant if s == 2 else True)
                total[m] -= grams[v][i[m], j[m]]

    def sums(self, X, F):
        Y = [p for p in range(7) if p not in X]
        total = np.full(len(F), -144 * self.B, np.int64)
        for i in itertools.permutations(range(3)):
            for j in itertools.permutations(range(4)):
                x, y, c = [X[k] for k in i], [Y[k] for k in j], F[:, i][:, :, j]
                if cyc(x[0], x[1], y[0]) != cyc(x[0], y[1], y[0]):
                    total += self.A * (c[:, 0, 0] == c[:, 1, 1])
                total += self.P * (c[:, 0, 0] == c[:, 0, 1]) - self.Q * ((c[:, 0, 0] == c[:, 0, 1]) & (c[:, 1, 2] == c[:, 1, 3]))
                for o in (0, 1):
                    for w, pts in enumerate(([x[0], x[1], x[2], y[0], y[1]], [x[0], x[1], y[0], x[2], y[1]])):
                        if order(pts, o):
                            self.add(total, self.t1[w], c[:, :, :2].reshape(-1, 6), gap(pts, o, y[2]), c[:, :, 2].T, gap(pts, o, y[3]), c[:, :, 3].T, 27)
                    pts = [x[0]] + y
                    if order(pts, o):
                        self.add(total, self.t2, c[:, 0], gap(pts, o, x[1]), c[:, 1].T, gap(pts, o, x[2]), c[:, 2].T, 81)
                    pts = [x[0], y[0], y[1]]
                    if self.t3 is not None and order(pts, o):
                        pages = lambda k, l: [c[:, k, 0], c[:, k, 1], c[:, 0, l], c[:, k, l]]
                        self.add(total, self.t3, c[:, 0, :2], gap2(pts, o, x[1], y[2]), pages(1, 2), gap2(pts, o, x[2], y[3]), pages(2, 3), 81)
        return total


def big(path):
    """the certificate in BookCrossing/Flag/Data.lean"""
    return Certificate(path, r"d[abcd]_\d+", ("tab1a", "tab1b", "tab2", "tab3"), ("cA", "cB", "cP", "cQ"))


def small(path):
    """the certificate in BookCrossing/Stable/SmallData.lean"""
    return Certificate(path, r"s[abc]_\d+", ("stab1a", "stab1b", "stab2", None), ("sA", "sB", 0, 0))
