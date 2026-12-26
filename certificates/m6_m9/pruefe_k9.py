"""Second check of the certificate for K_{9,n}, without Lean (NumPy, exact integer arithmetic, less than a minute).

Reads the integer functions from BookCrossing/K9/Data.lean and tests for all pairs of types s, t, with
C(s, t) = least number of crossings between the edges at two vertices of the types s and t:

    M * C(s, t)  >=  3 * M + (sum of squares, evaluated at s and t)

(see Section 4 of the paper). C is computed from the positions of the vertices on the line.

The functions are given relative to the gap of a vertex, and the sum contains all rotations of them. So both sides stay the same
if s and t are rotated together. Therefore s can be in gap 0. The gaps 5, ..., 8 of t follow from the gaps 1, ..., 4 by exchanging s and t.
The pages can be renamed, so s runs over representatives.
Call: python3 pruefe_k9.py [directory with Data.lean]"""
import itertools, os, re, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DIR = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..", "BookCrossing", "K9")
START = time.time()
m = 9
text = open(os.path.join(DIR, "Data.lean"), encoding="utf-8").read()
k, c, M, lam = map(int, re.search(r"def C9 : CC := ⟨(\d+), (\d+), (\d+), (\d+), rT, rS, kT, kS⟩", text).groups())
assert k + 3 == m and lam == 3 * M


def functions(name):
    """list of (weight, half range, array [gap, set of a-vertices counted from the gap])"""
    block = re.search(r"def " + name + r" : List CFn := \[\n(.*?)\]\n(?=def|end)", text, re.S).group(1)
    out = []
    for line in block.split("\n"):
        e, o = map(int, re.match(r"\s*⟨(\d+), (\d+), fun", line).groups())
        numbers = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", line)]
        assert len(numbers) in (1, m) and all(x >> ((c + 1) * 2 ** m) == 0 for x in numbers)
        a = np.array([[(x >> ((c + 1) * s)) & (2 ** (c + 1) - 1) for s in range(2 ** m)] for x in numbers], dtype=np.int64)
        out.append((e, o, a))
    return out


# page functions, counted from the own gap: f(i) is the page of the edge to the i-th a-vertex after the gap
F = np.array(list(itertools.product(range(3), repeat=m)), dtype=np.int64)
SETS = np.stack([((F == p) << np.arange(m)).sum(1) for p in range(3)])      # SETS[p] = set of the i with f(i) = p, as a bit mask
MEMBER = (np.arange(2 ** m)[:, None] >> np.arange(m)) & 1
# representatives up to the names of the pages: the first page is 0, the next other page is 1
first = np.argmax(F != 0, axis=1)
REPS = np.nonzero((F[:, 0] == 0) & ((F.max(1) == 0) | (F[np.arange(len(F)), first] == 1)))[0]


def alternate(x, y, u, v):
    return (min(x, y) < u < max(x, y)) != (min(x, y) < v < max(x, y))


def one_page(d, shift):
    """table [S, T]: crossings on one page, if a vertex in gap 0 has edges to S and a vertex in gap d has edges to T; S and T are counted from the gaps"""
    a = [10 * i for i in range(m)]
    b, b2 = -5, 10 * d - 5 + shift
    K = np.array([[i != (d + j) % m and alternate(a[i], b, a[(d + j) % m], b2) for j in range(m)] for i in range(m)], dtype=np.int64)
    return MEMBER @ K @ MEMBER.T


def values(d):
    """values of all functions for the vertices in gap d: first kind (sum over the pages) and second kind (differences of pages), with the weights"""
    V, W = [], []
    for name in ("rT", "kT"):
        for e, o, a in FUNCTIONS[name]:
            for r in range(len(a)):
                x = a[(r + d) % len(a)][SETS]
                V.append(x.sum(0) - 3 * o)
                W.append(e)
    for name in ("rS", "kS"):
        for e, o, a in FUNCTIONS[name]:
            for r in range(len(a)):
                x = a[(r + d) % len(a)][SETS]
                V += [x[0] - x[1], x[0] - x[2], x[1] - x[2]]
                W += [e, e, e]
    return np.array(V), np.array(W)


FUNCTIONS = {name: functions(name) for name in ("rT", "rS", "kT", "kS")}
print("functions (first kind with all rotations and invariant, second kind likewise):", *[len(FUNCTIONS[x]) for x in ("rT", "kT", "rS", "kS")])
V0, W = values(0)
print("functions with all rotations: %d and %d" % (9 * len(FUNCTIONS["rT"]) + len(FUNCTIONS["kT"]), 9 * len(FUNCTIONS["rS"]) + len(FUNCTIONS["kS"])), flush=True)
worst, equal, pairs = None, 0, 0
for d in range(m // 2 + 1):
    V, _ = values(d)
    # all sums below are sums of integers with absolute value less than 2^53, so floating point numbers are exact
    assert int((W * np.abs(V0).max(1) * np.abs(V).max(1)).sum()) < 2 ** 53
    B = (W[:, None] * V).astype(np.float64)
    tables = [one_page(d, 0)] if d else [one_page(0, -1), one_page(0, 1)]
    low = None
    for part in np.array_split(REPS, 8):
        P = (V0[:, part].T.astype(np.float64) @ B).astype(np.int64)
        C = np.min([sum(K[SETS[p][part]][:, SETS[p]] for p in range(3)) for K in tables], axis=0)
        slack = M * C - lam - P
        low = int(slack.min()) if low is None else min(low, int(slack.min()))
        equal += int((slack == 0).sum())
        pairs += slack.size
    worst = low if worst is None else min(worst, low)
    print("gaps 0 and %d: smallest difference %d (divided by M: %.6f), %.0f s" % (d, low, low / M, time.time() - START), flush=True)
print("pairs checked:", pairs, " pairs with equality:", equal)
# the three types of the drawing of de Klerk, Pasechnik and Salazar
types = [(0, "000111222"), (3, "111222000"), (6, "222000111")]
cost = []
for g, f in types:
    for h, f2 in types:
        a = [10 * i for i in range(m)]
        cost.append(min(sum(f[i] == f2[j] and i != j and alternate(a[i], 10 * g - 5, a[j], 10 * h - 5 + s) for i in range(m) for j in range(m)) for s in (-1, 1)))
print("costs of the three types of the drawing:", cost, " mean:", sum(cost) / 9)
print("All inequalities hold:", worst >= 0, " so q_9 >= 3 and, with the drawing, q_9 = 3")
sys.exit(0 if worst >= 0 and sum(cost) == 27 else 1)
