"""Second check of the certificate for all m and n, without Lean (NumPy, exact 64-bit integers, about one second).

Reads the integer vectors from BookCrossing/Flag/Data.lean and tests for all 20 orders of three vertices a and three vertices b
and all 3^9 choices of the pages of the nine edges that

    sum over all 36 orders of the vertices of  [ A * crossing(a0 b0, a1 b1) - B - T1 - T2 - T3 ]  >= 0,

where T1, T2, T3 are the products of the vectors for two further vertices (see Section 6 of the paper).
Call: python3 pruefe_mn.py [path of Data.lean]"""
import itertools, os, re, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..", "BookCrossing", "Flag", "Data.lean")
text = open(path).read()
A = int(re.search(r"def cA : Nat := (\d+)", text).group(1))
B = int(re.search(r"def cB : Nat := (\d+)", text).group(1))


def table(name):
    """array [vector, arc, c0, c1, c2]"""
    block = re.search(r"def " + name + r" : List \(List Nat\) := \[\n(.*?)\]\n\n", text + "\n\n", re.S).group(1)
    rows = [[int(x, 16) for x in re.findall(r"0x[0-9a-f]+", line)] for line in block.split("\n") if "0x" in line]
    return np.array([[[((x >> (16 * k)) & 65535) - 16384 for k in range(27)] for x in row] for row in rows], dtype=np.int64).reshape(len(rows), len(rows[0]), 3, 3, 3)


TAB1, TAB3 = [table(f"tab1_{i}") for i in range(5)], table("tab3")
print("vectors:", [len(t) for t in TAB1], len(TAB3), " largest entry:", max(np.abs(t).max() for t in TAB1 + [TAB3]))


def cyc(x, y, z):
    return x < y < z or y < z < x or z < x < y


def names(c):
    """new names of the pages: in the order in which they appear at the roots, the others by size"""
    seen = list(dict.fromkeys(c))
    rest = [x for x in range(3) if x not in seen]
    return {x: i for i, x in enumerate(seen + rest)}


PATTERN = {(0, 0, 0): 0, (0, 0, 1): 1, (0, 1, 0): 2, (0, 1, 1): 3, (0, 1, 2): 4}
GRAM1 = np.zeros((3, 3, 3, 4, 27, 4, 27), np.int64)          # pages at the roots, arc and pages of z, arc and pages of z'
for c in itertools.product(range(3), repeat=3):
    p = names(c)
    t = TAB1[PATTERN[tuple(p[x] for x in c)]]
    q = [p[0], p[1], p[2]]
    v = t[:, :, q][:, :, :, q][:, :, :, :, q].reshape(len(t), 4, 27)
    GRAM1[c] = np.einsum("rgi,rhj->gihj", v, v)
GRAM3 = np.zeros((3, 6, 27, 6, 27), np.int64)
for c in range(3):
    p = names([c])
    q = [p[0], p[1], p[2]]
    v = TAB3[:, :, q][:, :, :, q][:, :, :, :, q].reshape(len(TAB3), 6, 27)
    GRAM3[c] = np.einsum("rgi,rhj->gihj", v, v)

F = np.array(list(itertools.product(range(3), repeat=9)), dtype=np.int64).reshape(-1, 3, 3)      # F[:, i, j] = page of a_i b_j
S3 = list(itertools.permutations(range(3)))


def arc1(x0, x1, x2, y, z):
    return 0 if cyc(x0, z, x1) else 1 if cyc(x1, z, x2) else 2 if cyc(x2, z, y) else 3


def arc3(x, y, a, b):
    if cyc(x, a, y):
        return (0 if cyc(x, a, b) else 1) if cyc(x, b, y) else 2
    return 3 if cyc(x, b, y) else 4 if cyc(y, a, b) else 5


def term1(X, Y, C, i, j):
    """three roots X[i], one root Y[j[0]]; C[:, a, b] is the page of the edge between X[a] and Y[b]"""
    x, y = [X[k] for k in i], [Y[k] for k in j]
    if not (cyc(x[0], x[1], x[2]) and cyc(x[2], y[0], x[0])):
        return 0
    code = lambda k: 9 * C[:, i[0], k] + 3 * C[:, i[1], k] + C[:, i[2], k]
    return GRAM1[C[:, i[0], j[0]], C[:, i[1], j[0]], C[:, i[2], j[0]], arc1(*x, y[0], y[1]), code(j[1]), arc1(*x, y[0], y[2]), code(j[2])]


def term3(X, Y, C, i, j):
    code = lambda a, b: 9 * C[:, a, j[0]] + 3 * C[:, i[0], b] + C[:, a, b]
    g = [arc3(X[i[0]], Y[j[0]], X[i[k]], Y[j[k]]) for k in (1, 2)]
    return GRAM3[C[:, i[0], j[0]], g[0], code(i[1], j[1]), g[1], code(i[2], j[2])]


def crossing(X, Y, C, i, j):
    x, y, u, v = X[i[0]], Y[j[0]], X[i[1]], Y[j[1]]
    alternate = (min(x, y) < u < max(x, y)) != (min(x, y) < v < max(x, y))
    return (C[:, i[0], j[0]] == C[:, i[1], j[1]]).astype(np.int64) * alternate


worst = None
for places in itertools.combinations(range(6), 3):
    X = list(places)
    Y = [p for p in range(6) if p not in places]
    total = np.zeros(len(F), np.int64)
    for i in S3:
        for j in S3:
            total += A * crossing(X, Y, F, i, j) - B - term1(X, Y, F, i, j) - term1(Y, X, F.transpose(0, 2, 1), j, i) - term3(X, Y, F, i, j)
    m = int(total.min())
    worst = m if worst is None else min(worst, m)
    print("a at", places, " smallest sum:", m)
print("All sums nonnegative:", worst >= 0)
print("Bound: B/(2A) =", B / (2 * A), "  fraction of C(m,2) C(n,2): 2B/A =", 2 * B / A)
sys.exit(0 if worst >= 0 else 1)
