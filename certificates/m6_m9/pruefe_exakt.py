"""Second check of the certificates for K_{6,n} and K_{9,n}, without Lean (NumPy, exact integer arithmetic).

Reads the integer functions from BookCrossing/K6/Data.lean or BookCrossing/K9/Data.lean and tests everything that the proof of
Theorem 1 uses (Section 4 of the paper). C(s, t) is the least number of crossings between the edges at two vertices of the types s and t,
computed here from the positions of the vertices on the line, and P(s, t) is the sum of squares evaluated at s and t.

 1. M * C(s, t) >= lam + P(s, t) for all pairs of types, with lam = M * l and l = 1 (m = 6) or l = 3 (m = 9);
 2. P(s, s) + 2 * (sum of e * a * V(s)) <= M * 3 l - lam for all types;
 3. the first function has the value 0 at the two types I, II and their images under permutations of the pages, and at least 2 at all other types;
 4. in the rows of I and II the difference in 1. is at least S, except for the types in the lists L1 and L2, which contain I and II;
 5. for the lists: E * C(s, t) >= E * l + sum g w(s) w(t) for all pairs, the same with 3 l instead of C(s, s) on the diagonal, and w1 + w2 + 1 is divisible by 3;
 6. the resulting bounds: the constant for all n, and the number n0 from which on the value is exact.

The functions are given relative to the gap of a vertex, and the sum contains all rotations of them. So both sides stay the same if s and t are rotated together,
and s can be in gap 0. In 1. the gaps of t above m / 2 follow by exchanging s and t. The pages can be renamed, so s runs over representatives.
Call: python3 pruefe_exakt.py [6 or 9] [directory with Data.lean]"""
import itertools, os, re, sys, time
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
m = int(sys.argv[1]) if len(sys.argv) > 1 else 6
DIR = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "..", "..", "BookCrossing", "K%d" % m)
START = time.time()
text = open(os.path.join(DIR, "Data.lean"), encoding="utf-8").read()
k, c, M, lam = map(int, re.search(r"def C%d : CC := ⟨(\d+), (\d+), (\d+), (\d+), rT, rS, h :: K, kS⟩" % m, text).groups())
l = m * (m - 3) // 18
assert k + 3 == m and lam == l * M


def function(line):
    e, o = map(int, re.match(r"\s*⟨(\d+), (\d+), fun", line).groups())
    numbers = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", line)]
    assert len(numbers) in (1, m) and all(x >> ((c + 1) * 2 ** m) == 0 for x in numbers)
    return e, o, np.array([[(x >> ((c + 1) * s)) & (2 ** (c + 1) - 1) for s in range(2 ** m)] for x in numbers], dtype=np.int64)


def functions(name):
    """list of (weight, half range, array [gap, set of a-vertices counted from the gap])"""
    return [function(x) for x in re.search(r"def " + name + r" : List CFn := \[\n(.*?)\]\n(?=def|end|/--)", text, re.S).group(1).split("\n")]


def number(name): return int(re.search(r"def " + name + r" : Nat := (\d+)", text).group(1))


H = function(re.search(r"def h : CFn :=\n(.*?)\n", text).group(1))
FUNCTIONS = {name: functions(name) for name in ("rT", "rS", "K", "kS")}
FUNCTIONS["kT"] = [H] + FUNCTIONS["K"]
AL = [0] + [int(x) for x in re.search(r"def al : List Int := \[(.*?)\]", text).group(1).split(",")]
S, INDEX = number("S"), [number("a1"), number("a2")]
assert len(AL) == len(FUNCTIONS["kT"]) and all(len(f[2]) == 1 for f in FUNCTIONS["kT"] + FUNCTIONS["kS"]) and all(len(f[2]) == m for f in FUNCTIONS["rT"] + FUNCTIONS["rS"])

# page functions, counted from the own gap: the digits of the index in base 3 are the pages of the edges to the following a-vertices
F = (np.arange(3 ** m)[:, None] // 3 ** np.arange(m)) % 3
SETS = np.stack([((F == p) << np.arange(m)).sum(1) for p in range(3)])      # SETS[p] = set of the i with f(i) = p, as a bit mask
MEMBER = (np.arange(2 ** m)[:, None] >> np.arange(m)) & 1
# representatives up to the names of the pages: the first page is 0, the next other page is 1
first = np.argmax(F != 0, axis=1)
REPS = np.nonzero((F[:, 0] == 0) & ((F.max(1) == 0) | (F[np.arange(len(F)), first] == 1)))[0]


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
    return np.min([sum(X[SETS[p][s]][:, SETS[p][t]] for p in range(3)) for X in TABLES[d]], axis=0)


def values(d):
    """values of all functions for the vertices in gap d: first kind (sum over the pages) and second kind (differences of pages), with the weights"""
    V, W = [], []
    for name in ("rT", "kT"):
        for e, o, a in FUNCTIONS[name]:
            for r in range(len(a)): V.append(a[(r + d) % len(a)][SETS].sum(0) - 3 * o); W.append(e)
    for name in ("rS", "kS"):
        for e, o, a in FUNCTIONS[name]:
            for r in range(len(a)): x = a[(r + d) % len(a)][SETS]; V += [x[0] - x[1], x[0] - x[2], x[1] - x[2]]; W += [e, e, e]
    return np.array(V), np.array(W)


good = True


def report(what, ok):
    global good
    good &= bool(ok)
    print(("ok    " if ok else "WRONG ") + what + "  (%.0f s)" % (time.time() - START), flush=True)


print("m = %d; functions up to rotation: %d of the first kind and %d of the second kind" % (m, len(FUNCTIONS["rT"]) + len(FUNCTIONS["kT"]), len(FUNCTIONS["rS"]) + len(FUNCTIONS["kS"])))
V0, W = values(0)
FV = [values(d)[0] for d in range(m)]
for V in FV: assert int((W * np.abs(V0).max(1) * np.abs(V).max(1)).sum()) < 2 ** 53      # sums of integers below 2^53, so floating point numbers are exact
allt = np.arange(3 ** m)


def slack(d, s, t):
    P = (V0[:, s].T.astype(np.float64) @ (W[:, None] * FV[d][:, t]).astype(np.float64)).astype(np.int64)
    return M * costs(d, s, t) - lam - P


# 1. all pairs
low, equal, pairs = None, 0, 0
for d in range(m // 2 + 1):
    for part in np.array_split(REPS, 8 if m > 6 else 1):
        x = slack(d, part, allt); low = int(x.min()) if low is None else min(low, int(x.min())); equal += int((x == 0).sum()); pairs += x.size
report("1. inequality for %d pairs of types, smallest difference %d, %d pairs with equality" % (pairs, low, equal), low >= 0)
# 2. diagonal
kT = [f[2][0][SETS].sum(0) - 3 * f[1] for f in FUNCTIONS["kT"]]
LIN = sum(f[0] * a * v for f, a, v in zip(FUNCTIONS["kT"], AL, kT))
DG = M * 3 * l - lam - (W[:, None] * V0 * V0).sum(0) - 2 * LIN
report("2. inequality for the diagonal, smallest difference %d" % DG.min(), DG.min() >= 0)
# 3. first function
I = [2] * (m // 3) + [1] * (m // 3) + [0] * (m // 3); II = [0] + I[1:-1] + [2]
assert INDEX == [sum(x * 3 ** i for i, x in enumerate(f)) for f in (I, II)]
opt = {sum(p[x] * 3 ** i for i, x in enumerate(f)) for f in (I, II) for p in itertools.permutations(range(3))}
report("3. the first function is 0 at %d page functions and at least 2 otherwise" % len(opt), set(np.flatnonzero(kT[0] == 0).tolist()) == opt and np.delete(kT[0], sorted(opt)).min() >= 2)
# 4. and 5. lists
for name, i in zip(("L1", "L2"), INDEX):
    E, g1, g2, rest, entries = re.search(r"def " + name + r" : Loc := ⟨(\w+), (\w+), (\w+), \[(.*?)\], \[\n(.*?)\]⟩\n", text, re.S).groups()
    E = int(E, 16); G = [int(x, 16) for x in [g1, g2] + rest.split(", ")]
    L = [(int(a), int(b), [int(x) for x in v.split(",")]) for a, b, v in re.findall(r"⟨(\d+), (\d+), \[(.*?)\]⟩", entries)]
    inlist = {(d, f) for d, f, _ in L}
    low, near, miss = None, 0, 0
    for d in range(m):
        x = slack(d, np.array([i]), allt)[0]; small = np.flatnonzero(x < S); near += len(small); miss += sum((d, int(f)) not in inlist for f in small)
        y = np.delete(x, [f for e, f in inlist if e == d]); low = int(y.min()) if low is None else min(low, int(y.min()))
    report("4. %s: %d types, %d types with difference below S, all others at least %d >= S = %d" % (name, len(L), near, low, S), miss == 0 and low >= S and (0, i) in inlist)
    assert all(len(v) == len(G) for _, _, v in L) and E > 0 and min(G) > 0
    ok, eq = all((1 + v[0] + v[1]) % 3 == 0 for _, _, v in L), 0
    for a, (d, f, v) in enumerate(L):
        ok &= E * l + sum(g * x * x for g, x in zip(G, v)) <= E * 3 * l
        for d2, f2, v2 in L[a:]:
            # rotate both types so that the first one is in gap 0
            C = int(costs((d2 - d) % m, np.array([f]), np.array([f2]))[0, 0]); z = E * C - E * l - sum(g * x * y for g, x, y in zip(G, v, v2)); ok &= z >= 0; eq += z == 0
    report("5. %s: certificate with %d functions, common factor %d, %d unordered pairs with equality" % (name, len(G), E, eq), ok)
# 6. bounds, see (4) in the paper: M Q >= sum of squares - KAP + slack, and Q is even
KAP = sum(f[0] * a * a for f, a in zip(FUNCTIONS["kT"], AL)); e = 4 * H[0]
q = KAP // M; q -= q % 2                                                    # largest even number <= KAP / M
n0 = 1
while min(e * u * u + S * (n0 - u) for u in range(min(n0, S // (2 * e) + 2) + 1)) <= KAP: n0 += 1
print("Q >= -%d for all n, since KAP / M = %.6f;  Q > 0 or all types in one list for n >= %d" % (q, KAP / M, n0))
print("So 2 c >= %d n (n - 3) - %d for all n, and for n >= %d the construction is optimal if n is divisible by 3%s." % (l, q, n0, " and also otherwise" if l == 1 else ""))
print("All checks passed:", good)
sys.exit(0 if good else 1)
