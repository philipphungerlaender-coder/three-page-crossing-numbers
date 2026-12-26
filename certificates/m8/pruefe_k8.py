"""Second check of the certificate for K_{8,n}, without Lean (NumPy, exact integer arithmetic).

Reads the integer functions from BookCrossing/K8/Data.lean and tests the inequalities that the proof of Theorem 2(c) uses (Section 6 of the paper).
C(s, t) is the least number of crossings between the edges at two vertices of the types s and t, computed here from the positions of the vertices
on the line. P(s, t) is the sum of squares evaluated at s and t, and W(s, t) = w(s) + w(t) - (sum of g(s) g(t)) is the weight of the pair.

 1. The functions w and g do not change if the pages are renamed. They are given relative to the gap of a vertex, so they do not depend on the gap.
 2. W(s, t) >= 1 for all pairs of types.
 3. M * W(s, t) * (3 C(s, t) - 7) >= P(s, t) for all pairs of types.

P contains all rotations of its functions. So both sides stay the same if s and t are rotated together, and s can be in gap 0.
The pages can be renamed, so s runs over representatives.
Call: python3 pruefe_k8.py [directory with Data.lean]"""
import itertools, os, re, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DIR = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..", "BookCrossing", "K8")
START, m = time.time(), 8
text = open(os.path.join(DIR, "Data.lean"), encoding="utf-8").read()
k, c, zero, zero2 = map(int, re.search(r"def C8 : CC := ⟨(\d+), (\d+), (\d+), (\d+), rT, rS, \[\], \[\]⟩", text).groups())
M, a, l, wmax = map(int, re.search(r"def Q8 : WC := ⟨C8, (\d+), (\d+), (\d+), (\d+), wt, gs⟩", text).groups())
assert k + 4 == m and zero == zero2 == 0 and (a, l) == (3, 7) and "wide2 v %d %d 0 (L.getD r 0)" % (c + 1, m) in text


def digits(x, bits, n):
    """the n digits of the number x in base 2^bits"""
    assert x >> (bits * n) == 0
    raw = x.to_bytes((bits * n + 7) // 8, "little")
    b = np.unpackbits(np.frombuffer(raw, dtype=np.uint8), bitorder="little")[:bits * n].reshape(n, bits).astype(np.int64)
    return b @ (np.int64(1) << np.arange(bits, dtype=np.int64))


def functions(name):
    """list of (weight, array [gap, set of a-vertices counted from the gap])"""
    out = []
    for line in re.search(r"def " + name + r" : List CFn := \[\n(.*?)\]\n(?=def|end|/--|noncomputable)", text, re.S).group(1).split("\n"):
        e, o, bits = map(int, re.match(r"\s*⟨(\d+), (\d+), tab (\d+) \[", line).groups())
        numbers = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", line)]
        assert len(numbers) == m
        out.append((e, np.array([digits(x, bits, 2 ** m) for x in numbers]) - o))
    return out


def table3(entry):
    bits, wide, deg, x = re.match(r"wide3 (\d+) (\d+) (\d+) 0 (0x[0-9a-f]+)", entry).groups()
    assert (int(wide), int(deg)) == (c + 1, m)
    return digits(int(x, 16), int(bits), 3 ** m)


rT, rS = functions("rT"), functions("rS")
w = table3(re.search(r"def wt : Nat := (.*)", text).group(1))
G = np.array([table3(x) - int(o) for o, x in re.findall(r"\((\d+), (wide3 .*?)\)", re.search(r"def gs : List \(Nat × Nat\) := \[\n(.*?)\]\n", text, re.S).group(1))])
print("functions up to rotation: %d of the first kind, %d of the second kind; %d functions g; M = %d" % (len(rT), len(rS), len(G), M))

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
    pos = [10 * i for i in range(m)]
    b, b2 = -5, 10 * d - 5 + shift
    X = np.array([[i != (d + j) % m and alternate(pos[i], b, pos[(d + j) % m], b2) for j in range(m)] for i in range(m)], dtype=np.int64)
    return MEMBER @ X @ MEMBER.T


good = True


def report(what, ok):
    global good
    good &= bool(ok)
    print(("ok    " if ok else "WRONG ") + what + "  (%.0f s)" % (time.time() - START), flush=True)


# 1. symmetry of the weights
sym = all((x[np.array((np.array(p)[F] * 3 ** np.arange(m)).sum(1))] == x).all() for p in itertools.permutations(range(3)) for x in [w, *G])
report("1. w and g do not change if the pages are renamed", sym)
# all numbers below stay far below 2^63
size = 8 * (9 * sum(e * int(np.abs(x).max()) ** 2 for e, x in rT) + 12 * sum(e * int(np.abs(x).max()) ** 2 for e, x in rS))
wsize = 2 * int(w.max()) + int((np.abs(G).max(1) ** 2).sum())
assert w.min() >= 0 and w.max() <= wmax and size < 2 ** 62 and M * wsize * 3 * m * m < 2 ** 62
XT, XS = np.array([x for _, x in rT]), np.array([x for _, x in rS])
ET, ES = np.array([e for e, _ in rT]), np.array([e for e, _ in rS])
weight, low, equal, pairs = None, None, 0, 0
for d in range(m):
    # sums over all functions and rotations of the products of the values at two one-page types
    A = sum((ET[:, None] * XT[:, r]).T @ XT[:, (r + d) % m] for r in range(m))
    B = sum((ES[:, None] * XS[:, r]).T @ XS[:, (r + d) % m] for r in range(m))
    same, other = A + 2 * B, A - B
    crossing = [one_page(0, -1), one_page(0, 1)] if d == 0 else [one_page(d, 0)]
    for part in np.array_split(REPS, 10):
        s, t = SETS[:, part], SETS
        C = np.min([sum(X[s[p]][:, t[p]] for p in range(3)) for X in crossing], axis=0)
        P = sum((same if p == q else other)[s[p]][:, t[q]] for p in range(3) for q in range(3))
        W = w[part][:, None] + w[None, :] - G[:, part].T @ G
        D = M * W * (3 * C - 7) - P
        weight = int(W.min()) if weight is None else min(weight, int(W.min()))
        low = int(D.min()) if low is None else min(low, int(D.min()))
        equal += int((D == 0).sum()); pairs += D.size
report("2. smallest weight of a pair: %d, largest possible weight below %d" % (weight, wsize), weight >= 1)
report("3. inequality for %d pairs of types, smallest difference %d, %d pairs with equality" % (pairs, low, equal), low >= 0)
print("So 6 c >= 7 n^2 - 84 n for the number c of crossings of every 3-page drawing of K_{8,n}.")
print("All checks passed:", good)
sys.exit(0 if good else 1)
