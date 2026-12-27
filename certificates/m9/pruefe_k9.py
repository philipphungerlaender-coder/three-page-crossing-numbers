"""Second check of the proof for K_{9,n}, without Lean (NumPy, exact integer arithmetic, about half a minute).

Reads the data in BookCrossing/K9 and tests everything that the proof of Theorem 3(b) uses. C(s, t) is the least number of crossings between the edges at two vertices of the types s and t,
computed here from the positions of the vertices on the line, and P(s, t) is the sum of squares evaluated at s and t. E(T) = c(T) - 3 n (n - 3) / 2 for a list T of n types with c(T) crossings.

 1. the clusters: 18 clusters with three parts of 8 types, and a smaller cluster with three parts of 2 types inside of each of them; two types in different parts have no crossings;
 2. M * C(s, t) >= lam + P(s, t) + mu * W(s, t) + nu * W'(s, t) for all pairs of types; W is 1 for two types in the same part of a cluster, -1 for two types in different parts
    of a cluster, and 0 otherwise, W' is the same for the smaller clusters;
 3. two inequalities for the diagonal;
 4. every type has at least 9 crossings with three types from the three parts of a cluster; the types with 9, 10 and 11 crossings with some triple of the base cluster are
    in the lists F0, XA and YA; the function q is at most the least number of crossings with a triple, minus 9;
 5. lists from F0: every type can be replaced by one of 65 types, and for these the bound follows from three quadratic forms and a search for all lists of 7 and 8 types;
 6. lists with one or two types from XA or one type from YA and at least 3 (or 2) types from F0: a quadratic form;
 7. the bounds for all n >= 15.

The functions are given relative to the gap of a vertex, and the sum contains all rotations of them. So both sides of 2. stay the same if s and t are rotated together,
and s can be in gap 0. The gaps of t above m / 2 follow by exchanging s and t. The pages can be renamed, so s runs over representatives.
Call: python3 pruefe_k9.py [directory BookCrossing/K9]"""
import itertools, os, re, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DIR = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..", "BookCrossing", "K9")
START, good, m = time.time(), True, 9


def read(name): return open(os.path.join(DIR, name), encoding="utf-8").read()


def report(what, ok):
    global good
    good &= bool(ok)
    print(("ok    " if ok else "WRONG ") + what + "  (%.0f s)" % (time.time() - START), flush=True)


# ---------------------------------------------------------------- types and crossings
# page functions, counted from the own gap: the digits of the index in base 3 are the pages of the edges to the following a-vertices
n3, n2 = 3 ** m, 2 ** m
F = (np.arange(n3)[:, None] // 3 ** np.arange(m)) % 3
SETS = np.stack([((F == p) << np.arange(m)).sum(1) for p in range(3)])      # SETS[p] = set of the i with f(i) = p, as a bit mask
MEMBER = (np.arange(n2)[:, None] >> np.arange(m)) & 1
index = lambda f: sum(int(x) * 3 ** i for i, x in enumerate(f))


def alternate(x, y, u, v): return (min(x, y) < u < max(x, y)) != (min(x, y) < v < max(x, y))


def one_page(d, shift):
    """table [S, T]: crossings on one page, if a vertex in gap 0 has edges to S and a vertex in gap d has edges to T; S and T are counted from the gaps"""
    a = [10 * i for i in range(m)]
    b, b2 = -5, 10 * d - 5 + shift
    X = np.array([[i != (d + j) % m and alternate(a[i], b, a[(d + j) % m], b2) for j in range(m)] for i in range(m)], dtype=np.int64)
    return MEMBER @ X @ MEMBER.T


TABLES = [[one_page(0, -1), one_page(0, 1)]] + [[one_page(d, 0)] for d in range(1, m)]


def costs(d, s, t):
    """matrix of the least numbers of crossings, s in gap 0 and t in gap d"""
    return np.min([sum(X[SETS[p][s]][:, SETS[p][t]] for p in range(3)) for X in TABLES[d % m]], axis=0)


def matrix(A, B):
    """costs for two lists of types (gap, index)"""
    A, B = np.array(A), np.array(B)
    C = np.zeros((len(A), len(B)), dtype=np.int64)
    for g in set(A[:, 0]):
        for h in set(B[:, 0]):
            i, j = np.flatnonzero(A[:, 0] == g), np.flatnonzero(B[:, 0] == h)
            C[np.ix_(i, j)] = costs(int(h - g), A[i, 1], B[j, 1])
    return C


# ---------------------------------------------------------------- data
data, opt_file, short, vectors = read("Data.lean"), read("Opt.lean"), read("Short.lean"), read("Vectors.lean")
k, c, M, lam = map(int, re.search(r"def C9 : CC := ⟨(\d+), (\d+), (\d+), (\d+), rT, rS, kT, kS⟩", data).groups())
natural = lambda s, name: int(re.search(rf"def {name} : Nat := (0x[0-9a-f]+|\d+)", s).group(1), 0)
integers = lambda s, name: [int(x) for x in re.search(rf"def {name} : List Int := \[([^\]]*)\]", s).group(1).split(",")]
mu, nu, D1, D2, al1, al2 = natural(data, "mu"), natural(data, "nu"), natural(data, "D1"), natural(data, "D2"), integers(data, "al1"), integers(data, "al2")


def functions(name):
    """list of (weight, array [gap, set of a-vertices counted from the gap])"""
    out = []
    for line in re.search(rf"def {name} : List CFn := \[\n(.*?)\]\n", data, re.S).group(1).split("\n"):
        e, o, v = map(int, re.match(r"\s*⟨(\d+), (\d+), tab (\d+) \[", line).groups())
        a = np.array([[(x >> (v * s)) & (2 ** v - 1) for s in range(n2)] for x in (int(h, 16) for h in re.findall(r"0x[0-9a-f]+", line))], dtype=np.int64)
        assert a.max() < 2 * o
        out.append((e, a - o))
    return out


FUNCTIONS = {name: functions(name) for name in ("rT", "rS", "kT", "kS")}
assert k + 3 == m and all(len(a) == 1 for name in ("kT", "kS") for e, a in FUNCTIONS[name]) and all(len(a) == m for name in ("rT", "rS") for e, a in FUNCTIONS[name])

# ---------------------------------------------------------------- 1. clusters
ends = [(a, b) for a in range(3) for b in range(3) if (a, b) != (1, 1)]
X8 = [(a, 0, 0, 1, 1, 1, 2, 2, b) for a, b in ends]
X2 = [(0, 0, 0, 1, 1, 1, 2, 2, 2), (2, 0, 0, 1, 1, 1, 2, 2, 0)]
sigma, pages = (2, 0, 1), list(itertools.permutations(range(3)))


def clusters(X):
    """all clusters as sets of three parts; every cluster arises from the base cluster by a rotation and a permutation of the pages"""
    out = set()
    for g in range(m):
        for p in pages:
            parts, q = [], (0, 1, 2)
            for j in range(3):
                parts.append(frozenset(((g + 3 * j) % m, index(p[q[x]] for x in f)) for f in X))
                q = tuple(sigma[x] for x in q)
            out.add(frozenset(parts))
    return out


K8, K2 = clusters(X8), clusters(X2)
BASE = [[(3 * j, index((sigma[sigma[x]] if j == 2 else sigma[x] if j == 1 else x) for x in f)) for f in X8] for j in range(3)]
entries = lambda name: [tuple(map(int, x)) for x in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", re.search(rf"def {name} : List Opt := \[\n(.*?)\]\n", opt_file, re.S).group(1))]


def numbers(L):
    """clusters as in the Lean files: number and part of every type"""
    return {((g + g0) % m, i): (6 * g0 + q, p) for i, g, q, p in L for g0 in range(m)}


def as_sets(N): return {frozenset(frozenset(t for t, x in N.items() if x == (c, p)) for p in range(3)) for c in {x[0] for x in N.values()}}


N8, N2 = numbers(entries("opt")), numbers(entries("opt2"))
flat = lambda K: sorted(t for c in K for p in c for t in p)
base_list = [[(3 * j, int(x)) for x in y.split(",")] for j, y in enumerate(re.findall(r"\[([\d, ]+)\]", re.search(r"def base : List \(List Nat\) := (.*)", opt_file).group(1)))]
zero = all(matrix(sorted(p), sorted(q)).max() == 0 for c in K8 for p in c for q in c if p != q)
report("1. %d clusters of 24 types and %d smaller ones, all types different, no crossings between different parts" % (len(K8), len(K2)),
       len(K8) == 18 and len(K2) == 18 and len(set(flat(K8))) == 432 and len(set(flat(K2))) == 108 and as_sets(N8) == K8 and as_sets(N2) == K2 and all(N8[t] == N2[t] for t in N2)
       and [sorted(b) for b in BASE] == [sorted(b) for b in base_list] and zero)


# ---------------------------------------------------------------- 2. all pairs of types
def values(d):
    """values of all functions for the vertices in gap d: first kind (sum over the pages) and second kind (differences of pages), with the weights"""
    V, W = [], []
    for name in ("rT", "kT"):
        for e, a in FUNCTIONS[name]:
            for r in range(len(a)): V.append(a[(r + d) % len(a)][SETS].sum(0)); W.append(e)
    for name in ("rS", "kS"):
        for e, a in FUNCTIONS[name]:
            for r in range(len(a)): x = a[(r + d) % len(a)][SETS]; V += [x[0] - x[1], x[0] - x[2], x[1] - x[2]]; W += [e, e, e]
    return np.array(V), np.array(W)


FV = [values(d)[0] for d in range(m // 2 + 1)]
V0, W = values(0)
for V in FV: assert int((W * np.abs(V0).max(1) * np.abs(V).max(1)).sum()) < 2 ** 53      # sums of integers below 2^53, so floating point numbers are exact
first = np.argmax(F != 0, axis=1)
REPS = np.nonzero((F[:, 0] == 0) & ((F.max(1) == 0) | (F[np.arange(n3), first] == 1)))[0]    # up to the names of the pages: the first page is 0, the next other page is 1
allt, low, pairs = np.arange(n3), None, 0
for d in range(m // 2 + 1):
    for part in np.array_split(REPS, 8):
        x = M * costs(d, part, allt) - lam - (V0[:, part].T.astype(np.float64) @ (W[:, None] * FV[d]).astype(np.float64)).astype(np.int64)
        for N, w in ((N8, mu), (N2, nu)):
            for i, s in enumerate(part):
                if (0, int(s)) in N:
                    c0, p0 = N[(0, int(s))]
                    for (g, t), (c1, p1) in N.items():
                        if g == d and c1 == c0: x[i, t] -= w if p1 == p0 else -w
        low = int(x.min()) if low is None else min(low, int(x.min())); pairs += x.size
report("2. inequality for %d pairs of types, smallest difference %d" % (pairs, low), low >= 0)

# ---------------------------------------------------------------- 3. diagonal
kT = [(e, a[0][SETS].sum(0)) for e, a in FUNCTIONS["kT"]]
square = (W[:, None] * V0 * V0).sum(0) + np.array([mu * ((0, t) in N8) + nu * ((0, t) in N2) for t in range(n3)])
qt = natural(short, "qt")
q = np.array([(qt >> (2 * t)) & 3 for t in range(n3)])
L1 = square + 2 * sum(e * a * v for (e, v), a in zip(kT, al1))
L2 = square + 2 * sum(e * a * v for (e, v), a in zip(kT, al2)) - M * q
KAP = [sum(e * a * a for (e, v), a in zip(kT, al)) for al in (al1, al2)]
report("3. two inequalities for the diagonal, smallest differences %d and %d" % (D1 - L1.max(), D2 - L2.max()), L1.max() <= D1 and L2.max() <= D2)

# ---------------------------------------------------------------- 4. crossings with triples
types = [(g, t) for g in range(m) for t in range(n3)]


def with_triples(parts):
    """for every type the least number of crossings with three types from the three parts"""
    out = np.zeros((m, n3), dtype=np.int64)
    for p in parts:
        for g in range(m):
            out[g] += np.min([costs(g - h, [s], allt)[0] for h, s in p], axis=0)
    return out


R = with_triples(BASE)
near = [[tuple(map(int, x)) for x in re.findall(r"\((\d+), (\d+)\)", line)] for line in re.findall(r"\[((?:\(\d+, \d+\)(?:,\s*)?)*)\]", re.search(r"def near : List \(List \(Nat × Nat\)\) := \[\n(.*?)\]\n/--", short, re.S).group(1) + "]")]
table = np.full((m, n3), 12)
for d, line in enumerate(near):
    for t, v in line: table[d, t] = 12 - v
F0 = [((int(d), int(t)), int(i)) for d, t, i in re.findall(r"\(⟨(\d+), (\d+), \[\]⟩, (\d+)\)", vectors)]


def groups(name):
    """types with vectors: list of (type, vector, sum, square)"""
    s = re.search(rf"def {name} : List \(List NX\) := \[\n(.*?)\n(?=end|/--)", vectors, re.S).group(1)
    return [((d, int(t)), [int(x) for x in v.split(",")], int(a), int(b)) for d, part in enumerate(re.split(r"\n (?=\[)", " " + s)) for t, a, b, v in re.findall(r"⟨(\d+), (\d+), (\d+), \[([^\]]*)\]⟩", part)]


XA, YA = groups("XA"), groups("YA")
lists = [sorted(t for t, i in F0), sorted(x[0] for x in XA), sorted(x[0] for x in YA)]
report("4. every type has at least 9 crossings with a triple; %d, %d and %d types with 9, 10 and 11 crossings" % tuple(map(len, lists)),
       R.min() == 9 and len(near) == m and all(sorted(map(tuple, np.argwhere(R == 9 + i).tolist())) == lists[i] for i in range(3)) and (np.minimum(R, 12) == table).all())
least = np.min([with_triples([sorted(p) for p in c])[0] for c in K8], axis=0) - 9       # types in gap 0 and all clusters
report("4. the function q is at most the least number of crossings with a triple, minus 9", (q <= least).all())

# ---------------------------------------------------------------- 5. lists from F0
exact, forms = read("Exact/Data1.lean"), read("Exact/Forms1.lean")
A = int(re.search(r"def A1 : Mat := ⟨(\d+), R1⟩", forms).group(1))
row = natural(exact, "R1")
D = np.array([[(row >> (9 * (A * i + j))) & 511 for j in range(A)] for i in range(A)])
nats = lambda s, name: [int(x) for x in re.search(rf"def {name} : List Nat := \[([^\]]*)\]", s).group(1).split(",")]
ix = [i for t, i in F0]
report("5. %d types are replaced by one of %d types; the costs are not larger" % (len(F0), A), (D == D.T).all() and (D[np.ix_(ix, ix)] <= matrix(lists[0], lists[0])[np.ix_(*[[lists[0].index(t) for t, i in F0]] * 2)]).all())
X, Y, Z = (nats(exact, f"{n}1") for n in "XYZ")
report("5. one type from each of X, Y, Z (%d, %d and %d types): pairwise cost 0, together at least 9 with every type" % (len(X), len(Y), len(Z)),
       all(D[a, b] == D[a, c] == D[b, c] == 0 and (D[a] + D[b] + D[c]).min() >= 9 for a, b, c in itertools.product(X, Y, Z)))


def form(name):
    """scale, constant b, weights, and for every type its index, its number w and its vector"""
    x = re.search(rf"def {name} : QC := ⟨(\d+), (\d+), \[([^\]]*)\], \[(.*?)\]⟩\n", forms, re.S)
    z = re.findall(r"⟨(\d+), (\d+), \[([^\]]*)\]⟩", x[4] + "]⟩")
    return (int(x[1]), int(x[2]), np.array([int(a) for a in x[3].split(",")], dtype=object), [int(a[0]) for a in z],
            np.array([int(a[1]) for a in z], dtype=object), np.array([[int(v) for v in a[2].split(",")] for a in z], dtype=object))


# quadratic forms: 2 <u, v> + w + w' <= 2 E (D - 3) for all pairs, <u, u> + b <= 6 E + 9 w, and 5 b > 2 E
for x, name, S in zip("abc", "XYZ", (X, Y, Z)):
    E, b, G, idx, w, U = form("Q1" + x)
    P, H = (U * G) @ U.T, D[np.ix_(idx, idx)].astype(object)
    report("5. quadratic form for the %d types outside %s" % (len(idx), name), (2 * P + w[:, None] + w[None] <= 2 * E * (H - 3)).all() and (np.diag(P) + b <= 6 * E + 9 * w).all() and 5 * b > 2 * E and min(G) > 0 and min(w) >= 0 and sorted(idx + S) == list(range(A)))
# all multisets of n types with cost at most B[n]. If one element is removed, the cost decreases on average by the fraction 2 / n, so B[n - 1] = floor(B[n] (n - 2) / n) suffices
B = {8: 62}
for n in range(8, 2, -1): B[n - 1] = B[n] * (n - 2) // n
sets, cost, count, seven = np.arange(A, dtype=np.uint8)[:, None], np.zeros(A, int), [A], None
for n in range(2, 9):
    total = sum(D[sets[:, i]] for i in range(sets.shape[1])) + cost[:, None]
    a, t = np.nonzero(total <= B[n])
    new, cost = np.sort(np.c_[sets[a], t.astype(np.uint8)], axis=1), total[a, t]
    if len(new): new, i = np.unique(new, axis=0, return_index=True); cost = cost[i]
    sets = new; count.append(len(sets))
    if n == 7: seven = int(cost.min())
report("5. multisets of 1, ..., 8 types with cost at most %s: %s; 7 types cost at least %d, 8 types at least 63" % ([0] + [B[n] for n in range(2, 9)], count, seven), seven >= 45 and count[7] == 0)

# ---------------------------------------------------------------- 6. one or two types outside of F0
E, o, r, b1, K1, b2, K2_, b3, K3 = map(int, re.search(r"def NK : NC := ⟨(.*?)⟩", vectors).group(1).split(","))
VA = [(int(i), int(w), [int(x) for x in v.split(",")], int(a), int(b)) for i, w, a, b, v in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+), \[([^\]]*)\]⟩", re.search(r"def VA : List NA := \[\n(.*?)\]\n/--", vectors, re.S).group(1))]
vec = lambda L, i: np.array([x[i] for x in L], dtype=np.int64) - o
VV, XX, YY = vec(VA, 2), vec(XA, 1), vec(YA, 1)
stored = all((sum(v) == a and sum((x - o) ** 2 for x in v) == b and len(v) == r) for v, a, b in [x[2:] for x in VA] + [x[1:] for x in XA + YA])
idx, w = [x[0] for x in VA], np.array([x[1] for x in VA])
rest = [(t, i) for t, i in F0 if t not in BASE[0]]                                       # the first part of the base cluster is missing
pos = [idx.index(i) for t, i in rest]
report("6. %d vectors for the types of F0 outside of the first part; inequality for all pairs" % len(VA), stored and (2 * VV @ VV.T + w[:, None] + w[None] + 6 * E <= 2 * E * D[np.ix_(idx, idx)]).all() and w.min() >= 0)
U, wu, nu_ = VV[pos], w[pos], (VV[pos] ** 2).sum(1)
CX, CY = matrix([x[0] for x in XA], [t for t, i in rest]), matrix([x[0] for x in YA], [t for t, i in rest])
report("6. %d types with 10 crossings, %d with 11 crossings: inequalities with all %d types of F0" % (len(XA), len(YA), len(rest)),
       (b1 + nu_ + 2 * XX @ U.T <= 2 * wu + 2 * E * CX).all() and (b2 + 6 * E + nu_ + 4 * XX @ U.T <= wu + 4 * E * CX).all() and (b3 + nu_ + 2 * YY @ U.T <= 2 * wu + 2 * E * CY).all())
nx = (XX ** 2).sum(1)
report("6. squares, and all pairs of types with 10 crossings", nx.max() <= K1 and (YY ** 2).sum(1).max() <= K3 and (nx[:, None] + nx[None] + 2 * XX @ XX.T <= K2_ + 2 * E * matrix([x[0] for x in XA], [x[0] for x in XA])).all())

# ---------------------------------------------------------------- 7. bounds; all values are lower bounds for 2 E(T), which is an even number
u = lambda n: 0 if n % 3 == 0 else 6                                                     # 2 E(T) for the drawings of the literature
up = lambda a, b: -(-a // b)
rest_one = [(up((lam - 3 * M) * n * (n - 1) + (6 * M - D1) * n - KAP[0], M) - (u(n) - 1), n, 0) for n in range(15, 400)]
rest_two, small = [], []
for n0 in range(0, 400):
    for k_ in range(1, 400):
        n = n0 + 3 * k_
        if n < 15: continue
        two = up((lam - 3 * M) * n0 * (n0 - 1) + (6 * M - D2) * n0 - KAP[1], M)         # 2 E(T0) + sum of q over T0
        rest_two.append((two + 6 * k_ - 3 - (u(n) - 1), n0, k_))
        if n0 >= 4:
            small.append((up((n0 - 1) * b1 + 6 * E - K1, E) + 2 * k_ - (u(n) - 1), n0, k_, "one type with 10"))
            small.append((up((n0 - 1) * b3 + 6 * E - K3, E) + 4 * k_ - (u(n) - 1), n0, k_, "one type with 11"))
            small.append((up((n0 - 2) * b2 + 6 * E - K2_, E) + 4 * k_ - (u(n) - 1), n0, k_, "two types with 10"))
report("7. bounds for all n >= 15 (tested up to n0, k < 400, all terms are increasing); smallest differences: no triple %s, many crossings %s, few crossings %s" % (min(rest_one), min(rest_two), min(small)),
       min(rest_one)[0] >= 0 and min(rest_two)[0] >= 0 and min(small)[0] >= 0 and lam > 3 * M and 6 * M > max(D1, D2) and KAP[0] < 16 * M)
print("All checks passed:", good)
sys.exit(0 if good else 1)
