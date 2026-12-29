"""Second check of the finite computations behind the values of nu_3(K_{5,n}) and nu_3(K_{7,n}), without Lean (NumPy, exact integers, about ten seconds).

Reads K5/Data1.lean, K5/Data2*.lean, K7/Data2*.lean and K7/Value.lean and tests for m = 5 and m = 7 (Sections 3 and 10 of the paper; t = 0|00112 or 2|2001112, L = 71/114 or 1581/982):
  1. the matrix C of the six types and the weights w; crossings are computed from the positions of the vertices on the line
  2. the least values f_m(n) of c(x) for x >= 0 with sum n: R(x) >= -28 and R(x) != -16 for m = 5, the 423 residues for m = 7, and a vector x that attains f_m(n) for every residue of n
  3. the numbers of crossings of the drawings for n <= 40 from the definition
  4. for m = 5, the inequality in the proof of Case 2: C(s,t') - L + (v(s) u(t') + u(s) v(t')) / 2 >= P(s,t') for all compatible types (for m = 7 see ../m7/pruefe_k7.py)
  5. the types s for which the difference d(s,s) of the two sides is 0, and the sets F = {y : d(y,s) = 0} for these types: they are the types of the images of the solution that contain t
     The pairs (y, z) of a type y of such an image x and a type z with (C x)_z = L, in both orders, are the pairs with equality (compared for m = 5, counted for m = 7)
  6. C - 1 (m = 5) and C - 2 (m = 7) are positive semidefinite on the types that belong to more than one image (elimination with exact fractions)
  7. the map from F to the six types that never increases a cost
  8. for m = 5, the inequality in Case 1: M (C(s,s') - L) >= P(s,s') for all types s, s' that are not images of t (for m = 7 see ../m7/pruefe_k7.py)
Call: python3 pruefe_werte.py [directory BookCrossing]"""
import itertools, math, os, re, sys, time
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DIR = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..", "BookCrossing")
START, FINE = time.time(), True


def report(text, ok):
    global FINE
    FINE &= bool(ok)
    print(("ok      " if ok else "ERROR   ") + text, f"({time.time() - START:.0f} s)", flush=True)


def semidefinite(A):
    """Is the symmetric integer matrix A positive semidefinite? Symmetric elimination with exact fractions"""
    A = [[Fraction(int(x)) for x in row] for row in A]
    while A:
        d, first = A[0][0], A[0][1:]
        if d < 0 or d == 0 and any(first): return False
        A = [[x - (first[i] * first[j] / d if d else 0) for j, x in enumerate(row[1:])] for i, row in enumerate(A[1:])]
    return True


def read(name): return open(os.path.join(DIR, name), encoding="utf-8").read()
def fields(x, width, number):
    """the number x written with digits of `width` bits, lowest digit first"""
    assert x >> (width * number) == 0
    raw = x.to_bytes((width * number + 7) // 8 + 16, "little")
    return [(int.from_bytes(raw[(width * k) // 8:(width * k) // 8 + width // 8 + 2], "little") >> ((width * k) % 8)) & ((1 << width) - 1) for k in range(number)]


SIX = {5: (["1|02211", "1|02111", "1|02110", "1|02100", "3|22012", "3|20012"], [33, 4, 26, 15, 1, 35], 114, 71, "0|00112"),
       7: (["2|2001112", "2|2001122", "3|0011222", "3|0011220", "6|1120021", "6|0120021"], [267, 82, 85, 263, 274, 11], 982, 1581, "2|2001112")}
def alternate(x, y, u, v): return (min(x, y) < u < max(x, y)) != (min(x, y) < v < max(x, y))


class Types:
    """types (gap, number of the page function); the vertex lies immediately before a_gap"""
    def __init__(self, m):
        self.m, self.K = m, 3 ** m
        self.F = np.array(list(itertools.product(range(3), repeat=m)), dtype=np.int64)
        self.nr = {tuple(f): k for k, f in enumerate(self.F.tolist())}
        self.sets = [((self.F == p) << np.arange(m)).sum(1) for p in range(3)]
        self.member = (np.arange(2 ** m)[:, None] >> np.arange(m)) & 1
        self.own = sum((self.F == p).sum(1) * ((self.F == p).sum(1) - 1) // 2 for p in range(3))
    def parse(self, s): return int(s[0]), self.nr[tuple(map(int, s[2:]))]
    def name(self, t): return f"{t[0]}|" + "".join(map(str, self.F[t[1]]))
    def table(self, g, h, shift):
        a, b, c = [10 * i for i in range(self.m)], 10 * g - 5, 10 * h - 5 + shift
        x = np.array([[i != j and alternate(b, a[i], c, a[j]) for j in range(self.m)] for i in range(self.m)], dtype=np.int64)
        return self.member @ x @ self.member.T
    def cost(self, g, rows, h, cols):
        """crossings of the types (g, rows) and (h, cols)"""
        def total(x): return sum(x[self.sets[p][rows]][:, self.sets[p][cols]] for p in range(3))
        return total(self.table(g, h, 0)) if g != h else np.minimum(total(self.table(g, g, 1)), total(self.table(g, g, -1)))
    def matrix(self, S, T):
        out = np.zeros((len(S), len(T)), dtype=np.int64)
        for g in range(self.m):
            i = [k for k, s in enumerate(S) if s[0] == g]
            for h in range(self.m):
                j = [k for k, s in enumerate(T) if s[0] == h]
                if i and j: out[np.ix_(i, j)] = self.cost(g, np.array([S[k][1] for k in i]), h, np.array([T[k][1] for k in j]))
        return out


def crossings(T, m, types):
    """number of crossings of the drawing with these types in this order, counted from the definition"""
    count, pos = {}, []
    for g, f in types:
        count[g] = count.get(g, 0) + 1; pos.append((g - 0.5 + 0.4 * count[g] / (len(types) + 1), f))
    total = 0
    for (x, f), (y, h) in itertools.combinations(pos, 2):
        total += sum(T.F[f][i] == T.F[h][j] and i != j and alternate(x, i, y, j) for i in range(m) for j in range(m))
    return total


def points(C, d, W, mu, lin, w, bound):
    """all integer vectors x with 0 <= x[last] < w[last] and R(x) <= bound, where R(x) = W x'Cx - W d'x - mu n^2 + lin n; every quadratic form in fractions"""
    last = min(range(6), key=lambda i: w[i]); order = [i for i in range(6) if i != last]
    Q = [[Fraction(W * int(C[i][j]) - mu) for j in range(6)] for i in range(6)]; b = [Fraction(lin - W * int(d[i])) for i in range(6)]; const, rows, rest = Fraction(0), [], order + [last]
    for i in order:
        p = Q[i][i]; assert p > 0
        a = {j: Q[i][j] / p for j in rest if j != i}; q = b[i] / (2 * p); rows.append((i, p, a, q)); const -= p * q * q
        for j in a:
            for k in a: Q[j][k] -= p * a[j] * a[k]
            b[j] -= 2 * p * a[j] * q
        rest.remove(i)
    assert Q[last][last] == 0 and b[last] == 0            # R does not change if w is added
    found = []
    def go(k, x, budget):
        if k < 0: found.append(tuple(x)); return
        i, p, a, q = rows[k]; z = sum(a[j] * x[j] for j in a) + q; r = Fraction(math.isqrt(int(budget / p * 10 ** 12)) + 1, 10 ** 6)
        for v in range(math.ceil(-r - z), math.floor(r - z) + 1):
            c = p * (v + z) ** 2
            if c <= budget: x[i] = v; go(k - 1, x, budget - c)
        x[i] = 0
    for v in range(w[last]):
        x = [0] * 6; x[last] = v; go(4, x, Fraction(bound) - const)
    return found


def certificate(m):
    """the functions of the second case and the multiplier u"""
    text = read(f"K{m}/Data2.lean")
    M, lam = map(int, re.search(r"def C2 : Cert := ⟨%d, \d+, (\d+), (\d+), Lt2, \[\]⟩" % m, text).groups())
    weights, values = [], []
    for part in re.findall(r"Lt2_\d+", re.search(r"def Lt2 : List Fn := (.*)", text).group(1)):
        for line in re.search(r"def " + part + r" : List Fn := \[\n(.*?)\]\n(?=def|end|/--)", read(f"K{m}/{part.replace('Lt2_', 'Data2_')}.lean"), re.S).group(1).split("\n"):
            e, v = map(int, re.match(r"\s*⟨(\d+), (\d+), fun", line).groups())
            x = [y - 2 ** v for z in re.findall(r"0x[0-9a-f]+", line) for y in fields(int(z, 16), v + 1, 2 ** m)]
            weights.append(e); values.append(x if len(x) == 3 * m * 2 ** m else 3 * x)
    kind, w, numbers, kap, den, num, u0, _ = re.search(r"def S2 : (Side|Wide) := ⟨(\d+), fun g => \[(.*?)\]\.getD g 0, (\d+), (\d+), (\d+), (\d+), (\d+)", text, re.S).groups()
    w, kap, u0 = int(w), int(kap), int(u0); extra = 8 if kind == "Side" else 10
    return M, weights, values, [[y % 2 ** w - u0 for y in fields(int(x, 16), w + extra, 3 ** m)] for x in numbers.split(", ")], kap, int(den), int(num), u0


def first_case(T, t):
    """Case 1: least value of M (C(s,s') - L) - P(s,s') over all types s, s' that are not images of t; also M, M L, the number of these types and the numbers of functions"""
    m = T.m; text = read(f"K{m}/Data1.lean"); images = set()
    M, ML = map(int, re.search(r"def C1 : Cert := ⟨%d, \d+, (\d+), (\d+), Lt1, Ls1⟩" % m, text).groups())
    for turn, flip, p in itertools.product(range(m), (False, True), itertools.permutations(range(3))):
        g, h = t[0], T.F[t[1]].tolist()
        if flip: h, g = h[::-1], (m - g) % m
        h = h[-turn:] + h[:-turn] if turn else h
        images.add(((g + turn) % m, T.nr[tuple(p[x] for x in h)]))
    S = [(g, a) for g in range(m) for a in range(T.K) if (g, a) not in images]; G, B = np.array(S).T
    weights, rows, number = [], [], []
    for name in ("Lt1", "Ls1"):                           # squares of the sum and of the differences of the values on the three pages
        lines = re.search(r"def " + name + r" : List Fn := \[\n(.*?)\]\n(?=def|end|/--)", text, re.S).group(1).split("\n"); number.append(len(lines))
        for line in lines:
            e, v = map(int, re.match(r"\s*⟨(\d+), (\d+), fun", line).groups())
            x = [y - 2 ** v for z in re.findall(r"0x[0-9a-f]+", line) for y in fields(int(z, 16), v + 1, 2 ** m)]
            x = np.array(x if len(x) == 3 * m * 2 ** m else 3 * x, dtype=np.int64); a, b, c = (x[p * m * 2 ** m + G * 2 ** m + T.sets[p][B]] for p in range(3))
            for y in ([a + b + c] if name == "Lt1" else [a - b, a - c, b - c]): weights.append(e); rows.append(y)
    X, w = np.array(rows), np.array(weights, dtype=np.int64); assert float((w * np.abs(X).max(1).astype(float) ** 2).sum()) < 2 ** 62
    return int((M * T.matrix(S, S) - ML - (X * w[:, None]).T @ X).min()), M, ML, len(S), number


def gram(weights, X, Y):
    """sum over k of weights[k] X[k][i] Y[k][j] as an array of Python integers; the factors are split into digits of 20 bits, so all floating point products are exact"""
    def digits(A):
        sign, A = np.where(A < 0, -1, 1), np.abs(A); out = []
        while A.any(): out.append(sign.astype(float) * (A & 0xFFFFF).astype(float)); A = A >> 20
        return out
    e = np.array(weights, dtype=object)[:, None]; total = 0
    for i, a in enumerate(digits(X * e)):
        for j, b in enumerate(digits(Y)):
            assert len(weights) * 2 ** 40 < 2 ** 53
            total = total + (a.T @ b).astype(np.int64).astype(object) * (1 << (20 * (i + j)))
    return total


for m in (5, 7):
    names, w, W, mu, root = SIX[m]; T = Types(m); six = [T.parse(x) for x in names]; C = T.matrix(six, six); d = np.diag(C); lin = int(d @ w)
    report(f"m = {m}: sum of the weights {sum(w)}, C w = {mu}, linear term {lin}", sum(w) == W and (C @ w == mu).all())
    cost = lambda x: (int(np.array(x) @ C @ np.array(x)) - int(d @ np.array(x))) // 2
    R = lambda x: 2 * W * cost(x) - mu * sum(x) ** 2 + lin * sum(x)
    if m == 5:
        low = points(C, d, W, mu, lin, w, -15)
        report(f"m = 5: {len(low)} vectors up to multiples of w with R(x) < -14, values {sorted({R(x) for x in low})}", min(map(R, low)) == -28 and -16 not in map(R, low))
        eps = lambda n: int(n % 114 in (2, 32)); f = lambda n: -((-(71 * n * n - 248 * n - 28)) // 228) + eps(n)
    else:
        low = points(C, d, W, mu, lin, w, 1963); small = {sum(x) % W for x in low}
        excess = int(re.search(r"def excess : Nat := (0x[0-9a-f]+)", read("K7/Value.lean")).group(1), 16)
        report(f"m = 7: {len(low)} vectors up to multiples of w with R(x) < 1964, least value {min(map(R, low))}, {W - len(small)} residues without such a vector", min(map(R, low)) == 0 and W - len(small) == 423 and excess == sum(1 << r for r in range(W) if r not in small))
        eps = lambda n: excess >> (n % 982) & 1; f = lambda n: -((-(1581 * n * n - 4910 * n)) // 1964) + eps(n)
    # a vector with nonnegative entries for every residue
    best = {}
    for x in points(C, d, W, mu, lin, w, 227 if m == 5 else 3927):
        k = max(-(a // b) for a, b in zip(x, w)); y = tuple(a + k * b for a, b in zip(x, w)); r = sum(y) % W
        if R(y) == 2 * W * f(sum(y)) - mu * sum(y) ** 2 + lin * sum(y) and (r not in best or sum(y) < sum(best[r])): best[r] = y
    report(f"m = {m}: a drawing with f(n) crossings for every n >= {max(sum(y) - r for r, y in best.items())}", len(best) == W and all(sum(y) == r for r, y in best.items()))
    N = 40; report(f"m = {m}: the drawings for n <= {N} have f(n) crossings (counted from the definition)", all(crossings(T, m, [t for t, k in zip(six, best[n]) for _ in range(k)]) == f(n) for n in range(N + 1)))

    # the certificates
    if m == 5:
        least, M, ML, size, number = first_case(T, T.parse(root))
        report(f"m = 5: Case 1, inequality for all pairs of the {size} types that are not images of {root}, {number[0]} + {number[1]} functions, least difference {least / M:.5f} M", ML * W == mu * M and size == 5 * 3 ** 5 - 60 and number == [26, 17] and 1000 * least > M)
    M, weights, values, U, kap, den, num, u0 = certificate(m); t = T.parse(root); assert (num, den) == (mu, W) and M == kap * den * 2 * u0
    everything = [(g, a) for g in range(m) for a in range(T.K)]; Ct = T.matrix(everything, [t])[:, 0]; own = np.tile(T.own, m)
    good = [i for i in range(len(everything)) if 2 * Ct[i] <= own[i] + T.own[t[1]]]; Z = [everything[i] for i in good]; s = np.array([own[i] for i in good])
    code = (T.F * 3 ** np.arange(m)).sum(1); u = np.array([U[g][code[a]] for g, a in Z], dtype=object); v = np.array([den * int(Ct[i]) - num for i in good], dtype=object)
    A = np.array(values, dtype=object); G, B = np.array([z[0] for z in Z]), np.array([z[1] for z in Z])
    X = sum(A[:, p * m * 2 ** m + G * 2 ** m + T.sets[p][B]] for p in range(3))
    def difference(I, J):
        """M times the difference of the two sides, and compatibility"""
        c = T.matrix([Z[i] for i in I], [Z[j] for j in J])
        left = kap * (2 * u0 * (den * c.astype(object) - num) + v[I][:, None] * u[J][None] + u[I][:, None] * v[J][None])
        return left - gram(weights, X[:, I], X[:, J]), 2 * c <= s[I][:, None] + s[J][None]
    every = np.arange(len(Z))
    if m == 5:
        D, comp = difference(every, every); least = min(x for x in D[comp]); report(f"m = 5: inequality for {int(comp.sum())} ordered pairs of compatible types, least difference {least}, {int((D[comp] == 0).sum())} pairs with equality", least == 0)
        equal = {(Z[i], Z[j]) for i, j in zip(*np.nonzero(comp & (D == 0)))}
    diagonal = kap * (2 * u0 * (den * s.astype(object) - num) + 2 * u * v) - sum(e * (x * x) for e, x in zip(weights, X))
    zero = np.array([i for i in every if diagonal[i] == 0]); report(f"m = {m}: {len(Z)} types compatible with {root}, d(s,s) = 0 for {len(zero)} of them, never negative", min(diagonal) == 0 and len(zero) == (13 if m == 5 else 14))
    # images of the solution that contain t; further types with (C w)_y = mu
    val = T.matrix(everything, six) @ np.array(w); full = six + [y for y, x in zip(everything, val) if x == mu and y not in six]; report(f"m = {m}: (C w)_y >= {mu} for all types y, equality for {len(full)} types", val.min() == mu and len(full) == (14 if m == 5 else 18))
    images = []
    for turn, flip, p in itertools.product(range(m), (False, True), itertools.permutations(range(3))):
        def image(y):
            g, a = y; h = T.F[a].tolist()
            if flip: h, g = h[::-1], (m - g) % m
            h = h[-turn:] + h[:-turn] if turn else h
            return (g + turn) % m, T.nr[tuple(p[x] for x in h)]
        new = [image(y) for y in full]
        if t in new[:6] and set(new) not in [set(x) for x in images]: images.append(new)
    D, comp = difference(zero, every); rows, unique, several = True, 0, []
    for i, row, c in zip(zero, D, comp):
        inside = [x for x in images if Z[i] in x]; N0 = {Z[j] for j in every if c[j] and row[j] == 0}
        rows &= len(inside) > 0 and N0 == set().union(*map(set, inside)) and any(Z[i] in x[:6] for x in inside)
        if len(inside) == 1: unique += 1
        else: several.append(Z[i])
    report(f"m = {m}: {len(images)} images of the solution contain {root}; {unique} types belong to one image, {len(several)} to more than one; the sets F are the images", rows and len(several) == (3 if m == 5 else 6))
    pairs = {(y, z) for x in images for y in x[:6] for z in x}; pairs |= {(z, y) for y, z in pairs}
    report(f"m = {m}: {len(pairs)} pairs of a type y of an image x of the solution and a type z with (C x)_z = {mu}/{W}, in both orders" + ("; these are the pairs with equality" if m == 5 else ""), len(pairs) == (371 if m == 5 else 524) and (m == 7 or pairs == equal))
    c = T.matrix(several, several); kappa = 1 if m == 5 else 2
    report(f"m = {m}: the matrix C - {kappa} on these {len(several)} types is positive semidefinite, and {kappa} > {mu}/{W}", semidefinite(c - kappa) and kappa * W > mu)
    c = T.matrix(full, full); pi = [i if i < 6 else [j for j in range(6) if (c[i, :6] == c[j, :6]).all()] for i in range(len(full))]
    ok = all(i < 6 or len(p) == 1 for i, p in enumerate(pi)); pi = [p if i < 6 else p[0] for i, p in enumerate(pi)]
    report(f"m = {m}: replacing the {len(full) - 6} further types by the six types does not increase any cost", ok and (c[np.ix_(pi, pi)] <= c).all())
print("everything confirmed" if FINE else "ERROR"); sys.exit(0 if FINE else 1)
