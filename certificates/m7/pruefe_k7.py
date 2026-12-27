"""Second check of the certificates for K_{7,n}, without Lean (NumPy, exact 64-bit integers, about one minute).

Reads the integer functions from BookCrossing/K7/Data1.lean and Data2*.lean and tests for all pairs of types s, t, with
C(s, t) = least number of crossings between the edges at two vertices of the types s and t, L = 1581/982 and T = type 2|2001112:

Case 1, s and t not in the orbit of T:
    C(s, t) - L  >=  sum of squares, evaluated at s and t
Case 2, s and t compatible with T and with each other, where v(s) = C(s, T) - L and u is given in Data2.lean:
    C(s, t) - L + (v(s) u(t) + u(s) v(t)) / 2  >=  sum of squares, evaluated at s and t

(see Section 10 of the paper). C is computed from the positions of the vertices on the line.
Call: python3 pruefe_k7.py [directory with the Lean files]"""
import itertools, os, re, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DIR = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..", "BookCrossing", "K7")
START = time.time()
NUM, DEN = 1581, 982


def read(name):
    return open(os.path.join(DIR, name), encoding="utf-8").read()


def fields(x, width, number):
    """the number x written with digits of `width` bits, lowest digit first"""
    assert x >> (width * number) == 0
    return [(x >> (width * k)) & ((1 << width) - 1) for k in range(number)]


def functions(text, name):
    """list of (weight, array [page, gap, set of a-vertices]); a function that does not depend on the page is given once"""
    block = re.search(r"def " + name + r" : List Fn := \[\n(.*?)\]\n(?=def|end|/--)", text, re.S).group(1)
    out = []
    for line in block.split("\n"):
        e, v = map(int, re.match(r"\s*⟨(\d+), (\d+), fun", line).groups())
        values = [y - 2 ** v for x in re.findall(r"0x[0-9a-f]+", line) for y in fields(int(x, 16), v + 1, 128)]
        a = np.array(values, dtype=np.int64).reshape(-1, 7, 128)
        assert len(a) in (1, 3)
        out.append((e, a if len(a) == 3 else np.repeat(a, 3, axis=0)))
    return out


# types: gap g and page f(i) of the edge to a_i; the vertex lies immediately before a_g
F = np.array(list(itertools.product(range(3), repeat=7)), dtype=np.int64)
SETS = np.stack([((F == p) << np.arange(7)).sum(1) for p in range(3)])      # SETS[p] = set of the i with f(i) = p, as a bit mask
CODE = (F * 3 ** np.arange(7)).sum(1)                                       # position of the page function in the packed numbers
NR = {tuple(f): k for k, f in enumerate(F.tolist())}
MEMBER = (np.arange(128)[:, None] >> np.arange(7)) & 1


def alternate(x, y, u, v):
    return (min(x, y) < u < max(x, y)) != (min(x, y) < v < max(x, y))


def pages(g, h, shift):
    """table [S, S']: crossings on one page, if the vertex in gap g has edges to S and the vertex in gap h has edges to S'"""
    a = [10 * i for i in range(7)]
    b, c = 10 * g - 5, 10 * h - 5 + shift
    x = np.array([[alternate(b, a[i], c, a[j]) and i != j for j in range(7)] for i in range(7)], dtype=np.int64)
    return MEMBER @ x @ MEMBER.T


def crossings(g, h):
    """C(s, t) for all types s in gap g and t in gap h"""
    def total(table):
        return sum(table[SETS[p]][:, SETS[p]] for p in range(3))
    return total(pages(g, h, 0)) if g != h else np.minimum(total(pages(g, g, 1)), total(pages(g, g, -1)))


C = {(g, h): crossings(g, h) for g in range(7) for h in range(g, 7)}
SELF = [np.diag(C[g, g]) for g in range(7)]

# the orbit of T under rotations, reflections and permutations of the pages
orbit = np.zeros((7, 3 ** 7), dtype=bool)
for turn in range(7):
    for flip in (False, True):
        f, g = [2, 0, 0, 1, 1, 1, 2], 2
        if flip:
            f, g = f[::-1], (7 - g) % 7
        f, g = f[-turn:] + f[:-turn] if turn else f, (g + turn) % 7
        for p in itertools.permutations(range(3)):
            orbit[g, NR[tuple(p[x] for x in f)]] = True
print("types in the orbit of 2|2001112:", orbit.sum())


def check(weights, values, left, allowed):
    """least value of left(g, h) - sum_k weights[k] values[k](s) values[k](t) over the allowed pairs, number of ordered pairs, number of ordered pairs with value 0"""
    size = [np.abs(x).max(1) for x in values]
    assert max(float((weights * a * b).sum()) for a in size for b in size) < 2 ** 62
    least, pairs, equal = None, 0, 0
    for g in range(7):
        for h in range(g, 7):
            d = left(g, h) - (values[g] * weights[:, None]).T @ values[h]
            d = d[allowed(g, h)]
            least = int(d.min()) if least is None else min(least, int(d.min()))
            pairs += d.size * (2 if g < h else 1)
            equal += int((d == 0).sum()) * (2 if g < h else 1)
    return least, pairs, equal


# Case 1
text = read("Data1.lean")
M, lam = map(int, re.search(r"def C1 : Cert := ⟨7, \d+, (\d+), (\d+), Lt1, Ls1⟩", text).groups())
assert M % DEN == 0 and lam == M // DEN * NUM
weights, values = [], [[] for _ in range(7)]
for e, a in functions(text, "Lt1"):                                         # squares of the sum of the three page values
    weights.append(e)
    for g in range(7):
        values[g].append(sum(a[p, g][SETS[p]] for p in range(3)))
squares = len(weights)
for e, a in functions(text, "Ls1"):                                         # squares of the differences of the page values
    for p, q in ((0, 1), (0, 2), (1, 2)):
        weights.append(e)
        for g in range(7):
            values[g].append(a[p, g][SETS[p]] - a[q, g][SETS[q]])
values = [np.array(x) for x in values]
least1, pairs, equal = check(np.array(weights), values, lambda g, h: M * C[g, h] - lam, lambda g, h: ~orbit[g][:, None] & ~orbit[h][None, :])
print(f"Case 1: {squares} + {(len(weights) - squares) // 3} functions, {pairs} ordered pairs, least difference {least1 / M:.6f} ({time.time() - START:.0f} s)", flush=True)

# Case 2
text = read("Data2.lean")
M, lam = map(int, re.search(r"def C2 : Cert := ⟨7, \d+, (\d+), (\d+), Lt2, \[\]⟩", text).groups())
parts = re.findall(r"Lt2_\d+", re.search(r"def Lt2 : List Fn := (.*)", text).group(1))
funs = [x for part in parts for x in functions(read(part.replace("Lt2_", "Data2_") + ".lean"), part)]
w, numbers, kap, den, num, u0, selfT = re.search(r"def S2 : Wide := ⟨(\d+), fun g => \[(.*?)\]\.getD g 0, (\d+), (\d+), (\d+), (\d+), (\d+)⟩", text).groups()
w, kap, u0 = int(w), int(kap), int(u0)
assert (int(num), int(den)) == (NUM, DEN) and u0 == 2 ** 16 and M == kap * DEN * 2 * u0
digits = [np.array(fields(int(x, 16), w + 10, 3 ** 7), dtype=np.int64)[CODE] for x in numbers.split(", ")]
U = [d % 2 ** w - u0 for d in digits]                                       # u = U / 2^16
T = NR[(2, 0, 0, 1, 1, 1, 2)]
CT = [C[2, g][T] if g >= 2 else C[g, 2][:, T] for g in range(7)]            # C(s, T)
assert SELF[2][T] == int(selfT)
good = [2 * CT[g] <= SELF[g] + SELF[2][T] for g in range(7)]                # compatible with T
print("types compatible with 2|2001112:", sum(x.sum() for x in good), " u between", min(x[y].min() for x, y in zip(U, good)) / u0, "and", max(x[y].max() for x, y in zip(U, good)) / u0)
weights = np.array([e for e, _ in funs])
values = [np.array([sum(a[p, g][SETS[p]] for p in range(3)) for _, a in funs]) for g in range(7)]
V = [DEN * x - NUM for x in CT]                                             # v = V / 982


def left(g, h):
    return kap * (2 * u0 * (DEN * C[g, h] - NUM) + V[g][:, None] * U[h][None, :] + U[g][:, None] * V[h][None, :])


def allowed(g, h):
    return good[g][:, None] & good[h][None, :] & (2 * C[g, h] <= SELF[g][:, None] + SELF[h][None, :])


least2, pairs, equal = check(weights, values, left, allowed)
print(f"Case 2: {len(funs)} functions, {pairs} ordered compatible pairs, least difference {least2 / M:.6f}, equality for {equal} pairs ({time.time() - START:.0f} s)")
ok = orbit.sum() == 84 and least1 > 0 and least2 >= 0 and all((x[y] > -u0).all() for x, y in zip(U, good))
print("Both inequalities hold:", ok)
sys.exit(0 if ok else 1)
